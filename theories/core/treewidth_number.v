From mathcomp Require Import all_boot.
From GraphTheory Require Import edone preliminaries digraph sgraph.
From GraphTheory Require Import treewidth minor excluded smerge.

Set SsrOldRewriteGoalsOrder.  (* change Set to Unset when porting the file, then remove the line when requiring MathComp >= 2.6 *)
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Set Bullet Behavior "Strict Subproofs".

(** * Treewidth

[treewidth G] is the least [k] such that [G] has a tree decomposition
whose bags have at most [k.+1] vertices. *)

(** ** Decompositions with few bags *)

Lemma smerge2_forest (T : forest) (x y : T) :
  x -- y \/ N(y) = set0 -> is_forest [set: smerge2 T x y].
Proof.
move=> xy; apply/K3_free_forest => M.
have MT : minor T (smerge2 T x y).
  case: xy => [xy|Ny0]; first exact: smerge2_minor.
  apply: sub_minor; exists val; first exact: val_inj.
  have Ny z : z -- y = false by rewrite sg_sym -in_opn Ny0 inE.
  move=> u v; rewrite /edge_rel/= !Ny !orbF.
  case: ifP => [/andP[/eqP <- _]|_]; first by rewrite sg_sym.
  by case: ifP => [/andP[/eqP <- _]|_].
have /K3_free_forest := @forest_is_forest T; apply; exact: minor_trans M.
Qed.

(** Merging [y] into [x], when the bag of [x] contains the bag of [y] *)
Lemma smerge2_decomp (G : sgraph) (T : forest) (B : T -> {set G}) (x y : T) :
  sdecomp T G B -> x != y -> x -- y \/ N(y) = set0 -> B y \subset B x ->
  exists (T' : forest) (B' : T' -> {set G}),
    [/\ sdecomp T' G B', width B' <= width B & #|T'| < #|T|].
Proof.
move=> decB xDy /smerge2_forest forest_T' /subsetP Byx.
suff decB' : sdecomp (Forest forest_T') G (fun u => B (val u)).
  exists (Forest forest_T'), (fun u => B (val u)); split => //.
    by apply/bigmax_leqP => u _; exact: leq_bigmax.
  by rewrite /= -(card_smerge2 x y).
pose f := smerge2_proj xDy.
have Bf t : B t \subset B (val (f t)).
  by rewrite smerge2_projE; case: ifP => // /eqP->; apply/subsetP.
split.
- move=> z; case: (sbag_cover decB z) => t zt; exists (f t).
  exact: (subsetP (Bf t)).
- move=> z1 z2 /(sbag_edge decB) [t /andP[z1t z2t]]; exists (f t).
  by rewrite (subsetP (Bf t)) // (subsetP (Bf t)).
- move=> z u v zu zv; apply: smerge2_proj_connect (sbag_conn decB zu zv).
  by move=> t; rewrite !inE => /(subsetP (Bf t)).
Qed.

(** A node with the same non-empty bag as another node has a neighbor
whose bag contains its bag *)
Lemma decomp_eq_bag (G : sgraph) (T : forest) (B : T -> {set G}) (t1 t2 : T) :
  sdecomp T G B -> t1 != t2 -> B t1 = B t2 -> B t1 != set0 ->
  exists2 s, t1 -- s & B t1 \subset B s.
Proof.
move=> decB t12 eqB /set0Pn[x xt1].
have xt2 : x \in B t2 by rewrite -eqB.
case/(connect_irredRP t12): (sbag_conn decB xt1 xt2) => p Ip _.
case: (splitL p t12) => s [t1s] [p' [Ep _]]; exists s => //.
apply/subsetP => y yt1; have yt2 : y \in B t2 by rewrite -eqB.
case/(connect_irredRP t12): (sbag_conn decB yt1 yt2) => q Iq /subsetP sub_q.
rewrite (forestP Ip Iq) in Ep.
suff : s \in q by move/sub_q; rewrite inE.
by rewrite Ep !inE.
Qed.

Lemma decomp_merge (G : sgraph) (T : forest) (B : T -> {set G}) :
  sdecomp T G B -> ~~ injectiveb B ->
  exists (T' : forest) (B' : T' -> {set G}),
    [/\ sdecomp T' G B', width B' <= width B & #|T'| < #|T|].
Proof.
move=> decB /injectivePn[t1 [t2 t12 eqB]].
have merge := smerge2_decomp decB.
case: (set_0Vmem N(t1)) => [N0|[s]].
  by apply: (merge t2 t1); [rewrite eq_sym|right|rewrite eqB].
rewrite in_opn => t1s.
suff [s' t1s' Bs'] : exists2 s', t1 -- s' & B t1 \subset B s'.
  apply: (merge s' t1) => //; first by rewrite eq_sym (sg_edgeNeq t1s').
  by left; rewrite sg_sym.
have [B0|Bn0] := eqVneq (B t1) set0; first by exists s; rewrite // B0 sub0set.
exact: decomp_eq_bag decB t12 eqB Bn0.
Qed.

(** At most [2 ^ #|G|] bags are needed *)
Lemma decomp_bounded (G : sgraph) (T : forest) (B : T -> {set G}) :
  sdecomp T G B ->
  exists (T' : forest) (B' : T' -> {set G}),
    [/\ sdecomp T' G B', width B' <= width B & #|T'| <= 2 ^ #|G|].
Proof.
elim/(size_ind (fun T : forest => #|T|)) : T B => T IH B decB.
case: (boolP (injectiveb B)) => [/injectiveP injB|/(decomp_merge decB)].
  exists T, B; split => //; apply: leq_trans (leq_card B injB) _.
  by rewrite -cardsT -powersetT card_powerset cardsT.
case=> T' [B' [decB' wB' ltT]].
case: (IH T' ltT B' decB') => T'' [B'' [decB'' wB'' leT]].
by exists T'', B''; split => //; exact: leq_trans wB'.
Qed.

(** Decompositions move along isomorphisms of forests *)
Lemma decomp_can (G : sgraph) (T1 T2 : forest) (B : T1 -> {set G})
  (f : T1 -> T2) (g : T2 -> T1) :
  cancel f g -> cancel g f -> {homo f : x y / x -- y} ->
  sdecomp T1 G B -> sdecomp T2 G (B \o g).
Proof.
move=> fK gK hom_f decB; split => /=.
- by move=> x; case: (sbag_cover decB x) => t xt; exists (f t); rewrite fK.
- by move=> x y /(sbag_edge decB)[t xyt]; exists (f t); rewrite fK.
- move=> x u v xu xv; rewrite -(gK u) -(gK v).
  apply: homo_connect (sbag_conn decB xu xv) => a b /=.
  by rewrite !inE !fK => /andP[/andP[-> ->] /hom_f].
Qed.

Lemma eq_sdecomp (T : forest) (G : sgraph) (B1 B2 : T -> {set G}) :
  B1 =1 B2 -> sdecomp T G B1 -> sdecomp T G B2.
Proof.
move=> eqB [c e n]; split => [x|x y /e[t]|x t1 t2].
- by case: (c x) => t; exists t; rewrite -eqB.
- by exists t; rewrite -!eqB.
- rewrite -!eqB => /n /[apply]; apply: connect_mono => u v /=.
  by rewrite !inE !eqB.
Qed.

(** ** Decidability of width bounds *)

(** The simple graph on ['I_m] whose edges are given by a set of pairs *)
Section OrdSGraph.
Variables (m : nat) (E : {set 'I_m * 'I_m}).

Definition ord_srel :=
  [rel i j : 'I_m | (i != j) && (((i, j) \in E) || ((j, i) \in E))].

Lemma ord_srel_sym : symmetric ord_srel.
Proof. by move=> i j /=; rewrite eq_sym orbC. Qed.

Lemma ord_srel_irrefl : irreflexive ord_srel.
Proof. by move=> i /=; rewrite eqxx. Qed.

Definition ord_sgraph := SGraph ord_srel_sym ord_srel_irrefl.

End OrdSGraph.

Definition sdecompb (T G : sgraph) (B : T -> {set G}) :=
  [&& [forall x, [exists t, x \in B t]],
      [forall x, forall y, x -- y ==> [exists t, (x \in B t) && (y \in B t)]] &
      [forall x, forall t1, forall t2, (x \in B t1) ==> (x \in B t2) ==>
         connect (restrict [pred t | x \in B t] sedge) t1 t2]].

Lemma sdecompP (T : forest) (G : sgraph) (B : T -> {set G}) :
  reflect (sdecomp T G B) (sdecompb B).
Proof.
apply: (iffP and3P) => [[/forallP c /forallP e /forallP n]|[c e n]]; split.
- by move=> x; apply/existsP.
- move=> x y xy; apply/existsP.
  by move/forallP: (e x) => /(_ y) /implyP; apply.
- move=> x t1 t2 xt1 xt2.
  by move/forallP: (n x) => /(_ t1) /forallP /(_ t2); rewrite xt1 xt2.
- by apply/forallP => x; apply/existsP.
- by apply/forallP => x; apply/forallP => y; apply/implyP => /e /existsP.
- apply/forallP => x; apply/forallP => t1; apply/forallP => t2.
  by apply/implyP => xt1; apply/implyP; exact: n.
Qed.

(** [tw_leqb G k] tests if [G] has a decomposition of width at most [k.+1] *)
Definition tw_leqb (G : sgraph) k :=
  [exists m : 'I_(2 ^ #|G|).+1, [exists E : {set 'I_m * 'I_m},
    [exists B : {ffun ord_sgraph E -> {set G}},
      [&& is_forestb [set: ord_sgraph E], sdecompb B & width B <= k.+1]]]].

Lemma tw_leqP (G : sgraph) k :
  reflect (exists (T : forest) (B : T -> {set G}),
             sdecomp T G B /\ width B <= k.+1)
          (tw_leqb G k).
Proof.
apply: (iffP idP) => [|[T [B [decB wB]]]].
  case/existsP => m /existsP[E /existsP[B /and3P[/is_forestP fE decB wB]]].
  by exists (Forest fE), B; split => //; exact/sdecompP.
case: (decomp_bounded decB) => T' [B' [decB' wB' leT]].
pose m : 'I_(2 ^ #|G|).+1 := Ordinal (leT : #|T'| < (2 ^ #|G|).+1).
pose E : {set 'I_m * 'I_m} := [set p | enum_val p.1 -- enum_val p.2 :> T'].
have EE (i j : ord_sgraph E) : i -- j = (enum_val i -- enum_val j :> T').
  rewrite /edge_rel/= !inE /= [enum_val j -- _]sg_sym orbb.
  by case: (eqVneq i j) => [->|] /=; rewrite ?sg_irrefl.
have forest_E : is_forest [set: ord_sgraph E].
  apply/K3_free_forest => M; have /K3_free_forest := @forest_is_forest T'.
  apply; apply: minor_trans M; apply/strict_is_minor/iso_strict_minor.
  apply: (@Diso' (ord_sgraph E) T' enum_val enum_rank enum_valK enum_rankK).
  by move=> i j; rewrite EE.
have decE : sdecomp (Forest forest_E) G (B' \o enum_val).
  apply: (decomp_can (T2 := Forest forest_E) enum_rankK enum_valK _ decB').
  by move=> x y /=; rewrite EE !enum_rankK.
apply/existsP; exists m; apply/existsP; exists E.
apply/existsP; exists [ffun i => B' (enum_val i)]; apply/and3P; split.
- exact/is_forestP.
- apply/(@sdecompP (Forest forest_E)).
  by apply: eq_sdecomp decE => i; rewrite ffunE.
- apply: leq_trans wB; apply: leq_trans wB'.
  by apply/bigmax_leqP => i _; rewrite ffunE; exact: leq_bigmax.
Qed.

(** ** Treewidth *)

Lemma exists_tw_leqb (G : sgraph) : exists k, tw_leqb G k.
Proof.
exists #|G|; apply/tw_leqP; case: (decomp_small (leqnSn #|G|)) => T [B decB].
by exists T, B.
Qed.

(** The least [k] such that [tw_leqb G k]. No axiom is used, but it is not
meant to be computed *)
Definition treewidth (G : sgraph) := ex_minn (exists_tw_leqb G).

Lemma treewidth_leqP (G : sgraph) k :
  treewidth G <= k <->
  exists (T : forest) (B : T -> {set G}), sdecomp T G B /\ width B <= k.+1.
Proof.
rewrite /treewidth; case: ex_minnP => n /tw_leqP[T [B [decB wB]]] min_n.
split => [nk|/tw_leqP/min_n//]; exists T, B; split => //.
by apply: leq_trans wB _.
Qed.

Lemma treewidth_decomp (G : sgraph) :
  exists (T : forest) (B : T -> {set G}),
    sdecomp T G B /\ width B <= (treewidth G).+1.
Proof. exact/treewidth_leqP. Qed.

Lemma treewidth_width (G : sgraph) (T : forest) (B : T -> {set G}) :
  sdecomp T G B -> treewidth G <= (width B).-1.
Proof. by move=> decB; apply/treewidth_leqP; exists T, B; rewrite leqSpred. Qed.

Lemma treewidth_card (G : sgraph) : treewidth G <= #|G|.-1.
Proof.
by apply/treewidth_leqP; apply: decomp_small; rewrite leqSpred.
Qed.

(** Treewidth is minor-monotone *)
Lemma treewidth_minor (G H : sgraph) : minor G H -> treewidth H <= treewidth G.
Proof.
move=> GH; case: (treewidth_decomp G) => T [B [decB wB]].
case: (width_minor decB GH) => B' [decB' wB']; apply/treewidth_leqP.
by exists T, B'; split => //; exact: leq_trans wB.
Qed.

Lemma treewidth_subgraph (G H : sgraph) :
  subgraph H G -> treewidth H <= treewidth G.
Proof. by move/sub_minor; exact: treewidth_minor. Qed.

Lemma treewidth_induced (G : sgraph) (S : {set G}) :
  treewidth (induced S) <= treewidth G.
Proof. exact/treewidth_minor/induced_minor. Qed.

Lemma treewidth_diso (G H : sgraph) : diso G H -> treewidth G = treewidth H.
Proof.
move=> iso_GH; apply/eqP; rewrite eqn_leq !treewidth_minor //.
  exact/strict_is_minor/iso_strict_minor/diso_sym.
exact/strict_is_minor/iso_strict_minor.
Qed.

(** ** Small treewidth and excluded minors *)

Lemma treewidth_forest (G : sgraph) :
  treewidth G <= 1 <-> is_forest [set: G].
Proof. by rewrite treewidth_leqP; exact: TW1_forest. Qed.

Lemma treewidth_K3_free (G : sgraph) : treewidth G <= 1 <-> ~ minor G 'K_3.
Proof. by rewrite treewidth_forest K3_free_forest. Qed.

Lemma treewidth_K4_free (G : sgraph) : treewidth G <= 2 <-> K4_free G.
Proof. by rewrite treewidth_leqP excluded_minor_TW2. Qed.

Lemma treewidth_Kn n : treewidth 'K_n = n.-1.
Proof.
apply/eqP; rewrite eqn_leq; have := treewidth_card 'K_n; rewrite card_ord => ->.
case: n => // n; case: (treewidth_decomp 'K_n.+1) => T [B [decB wB]].
by rewrite -ltnS; exact: leq_trans (Km_width decB) wB.
Qed.

Lemma minor_Kn_treewidth (G : sgraph) n :
  minor G 'K_n -> n.-1 <= treewidth G.
Proof. by move/treewidth_minor; rewrite treewidth_Kn. Qed.
