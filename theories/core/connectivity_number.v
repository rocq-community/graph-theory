From mathcomp Require Import all_boot.
From GraphTheory Require Import preliminaries digraph sgraph.
From GraphTheory Require Import connectivity degree.

Set SsrOldRewriteGoalsOrder.  (* change Set to Unset when porting the file,
  then remove the line when requiring MathComp >= 2.6 *)
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Set Bullet Behavior "Strict Subproofs".

(** * Vertex and Edge Connectivity

[κ(G)] is the largest [k] such that [G] is [k]-connected, and [λ(G)]
the least number of edges whose removal disconnects [G]. We prove
Whitney's theorem and the inequalities [κ(G) <= λ(G) <= δ(G)]. *)

(** ** Vertex connectivity *)

(** The vertex connectivity [κ(G)] is the largest [k] such that [G] is
[k]-connected. *)
Definition vconnectivity (G : sgraph) := \max_(k < #|G| | kconnectedb k G) k.
Notation "κ( G )" := (vconnectivity G) (format "κ( G )").

Section VConnectivity.
Variable G : sgraph.
Implicit Types (x y : G) (S : {set G}).

(** A [k]-connected graph has vertex connectivity at least [k]. *)
Lemma kconnected_vconnectivity k : k.-connected G -> k <= κ(G).
Proof.
move=> kG; have [ltkG _] := kG.
by apply: (leq_bigmax_cond (Ordinal ltkG)); apply/kconnectedP.
Qed.

(** A nonempty graph [G] is [κ(G)]-connected. *)
Lemma vconnectivity_kconnected : 0 < #|G| -> κ(G).-connected G.
Proof.
move=> G0; have /(eq_bigmax_cond val) [i /kconnectedP iG E] :
  0 < #|[pred k : 'I_#|G| | kconnectedb k G]|.
  apply/card_gt0P; exists (Ordinal G0); apply/kconnectedP; split => // S _.
by rewrite /vconnectivity E.
Qed.

(** A nonempty graph is [k]-connected iff [k <= κ(G)]. *)
Lemma vconnectivityP k : 0 < #|G| -> reflect (k.-connected G) (k <= κ(G)).
Proof.
move=> G0; apply: (iffP idP) => [le_k|]; last exact: kconnected_vconnectivity.
apply: (@kconnectedW (κ(G) - k)); rewrite subnKC //.
exact: vconnectivity_kconnected.
Qed.

(** The vertex connectivity is at most [#|G| - 1]. *)
Lemma vconnectivity_leq_card : κ(G) <= #|G|.-1.
Proof.
apply/bigmax_leqP => i _.
by rewrite -ltnS (leq_trans (ltn_ord i)) // leqSpred.
Qed.

(** In a nonempty graph, the vertex connectivity is less than [#|G|]. *)
Lemma vconnectivity_ltn_card : 0 < #|G| -> κ(G) < #|G|.
Proof. by case/vconnectivity_kconnected. Qed.

(** The vertex connectivity is at most the size of any separator. *)
Lemma vconnectivity_vseparator S : vseparator S -> κ(G) <= #|S|.
Proof.
move=> sepS; have [x [y [xS _ _]]] := sepS.
have /vconnectivity_kconnected [_ ->] // : 0 < #|G|.
by apply/card_gt0P; exists x.
Qed.

(** ** Whitney's theorem (global version of Menger's theorem) *)

(** Whitney's theorem: [G] is [k]-connected iff [k < #|G|] and any two
distinct vertices are joined by [k] independent paths. *)
Theorem kconnected_independent_pathsP k :
  k.-connected G <-> k < #|G| /\ forall x y, x != y -> k.-independent_paths x y.
Proof.
split => [[ltkG sepG]|[ltkG indG]]; last first.
  split => // S [x [y sepS]]; have [xS yS hitS] := sepS.
  have [p indp] := indG x y (separatesNeq sepS).
  have /fin_all_exists [f fP] i : exists z, z \in interior (p i) :&: S.
    have [z zp zS] := hitS (p i); exists z; rewrite !inE zS zp !andbT.
    by apply/norP; split; [apply: contraNneq xS|apply: contraNneq yS] => <-.
  have f_inj : injective f.
    move=> i j; apply: contra_eq => /indp /disjointP dis; apply/eqP => E.
    have /setIP [fi _] := fP i; have /setIP [fj _] := fP j.
    by apply: (dis (f i)); rewrite // E.
  rewrite -[k]card_ord -cardsT -(card_imset _ f_inj).
  apply/subset_leq_card/subsetP => _ /imsetP [i _ ->].
  by have /setIP [] := fP i.
split => // x y xDy.
have [xy|xNy] := boolP (x -- y); last first.
  by apply: theta => // S /separates_vseparator; exact: sepG.
pose e : IPath x y := Build_IPath (irred_edge xy).
case: k ltkG sepG => [_ _|k ltkG sepG]; first by exists (fun=> e) => -[].
(* [x] and [y] are adjacent: remove the edge and apply [theta] *)
pose G' := del_edge x y.
have xNy' : ~~ @edge_rel G' x y by rewrite /edge_rel /= !eqxx andbF.
have sepG' S : separates (x : G') y S -> k <= #|S|.
  move=> sepS; rewrite leqNgt; apply/negP => ltSk; have [xS yS _] := sepS.
  have /subsetPn [z _] : ~~ ([set: G] \subset x |: (y |: S)).
    apply: contraTN ltkG => /subset_leq_card; rewrite cardsT -leqNgt.
    move=> /leq_trans; apply; rewrite !cardsU1.
    by rewrite !inE (negbTE xDy) (negbTE xS) yS !add1n.
  rewrite !in_setU1 !negb_or => /and3P [zDx zDy zS].
  have yDx : y != x by rewrite eq_sym.
  case: (separates_case sepS zS) => [sepxz|sepzy].
    move/sepG: (separates_vseparator
                  (del_edge_separates (set22 x y) xDy zDy sepxz)).
    by rewrite cardsU1 yS ltnS leqNgt ltSk.
  move/sepG: (separates_vseparator
                (del_edge_separates (set21 x y) zDx yDx sepzy)).
  by rewrite cardsU1 xS ltnS leqNgt ltSk.
have [p indp] := theta xNy' xDy sepG'.
have liftG (q : @IPath G' x y) : {q' : IPath x y | interior q' = interior q}.
  have Iq : irred (Build_Path (del_edge_lift_proof (valP (val q)))).
    by move: (valP q); rewrite !irredE !nodesE.
  by exists (Build_IPath Iq); apply/setP => u; rewrite !inE !mem_path !nodesE.
pose r i := if unlift ord_max i is Some j then sval (liftG (p j)) else e.
exists r => i j; rewrite /r /independent.
case: unliftP => [i'|] ->; case: unliftP => [j'|] -> //; rewrite ?eqxx //.
- rewrite (inj_eq (@lift_inj _ _)) => /indp.
  by rewrite (svalP (liftG _)) (svalP (liftG _)).
- by rewrite interior_edgep disjoint_sym disjoints0.
- by rewrite interior_edgep disjoints0.
Qed.

(** In a [k]-connected graph, two distinct vertices are joined by [k]
independent paths. *)
Lemma kconnected_independent_paths k x y : k.-connected G -> x != y ->
  k.-independent_paths x y.
Proof. by move=> /kconnected_independent_pathsP [_]; apply. Qed.

End VConnectivity.

(** ** Edge connectivity *)

(** The edge connectivity [λ(G)] is the least size of an edge cut (a set of
edges whose deletion disconnects [G]), capped at [#|G| - 1]. *)
Definition econnectivity (G : sgraph) :=
  \big[minn/#|G|.-1]_(F : {set {set G}} | ~~ connectedb [set: rem_edges F])
    #|F|.
Notation "λ( G )" := (econnectivity G) (format "λ( G )").

Section EConnectivity.
Variable G : sgraph.
Implicit Types (x y : G) (F : {set {set G}}).

(** The edge connectivity is at most [#|G| - 1]. *)
Lemma econnectivity_leq_card : λ(G) <= #|G|.-1.
Proof. exact: bigminn_le_id. Qed.

(** The edge connectivity is at most the size of any edge cut. *)
Lemma econnectivity_cut F : ~ connected [set: rem_edges F] -> λ(G) <= #|F|.
Proof. by move=> nF; apply: geq_bigminn_cond; apply/connectedP. Qed.

(** A graph with at least two vertices has an edge cut of size [λ(G)]. *)
Lemma econnectivity_witness : 1 < #|G| ->
  exists2 F : {set {set G}}, ~ connected [set: rem_edges F] & #|F| = λ(G).
Proof.
move=> G1; have /card_gt0P [x _] : 0 < #|G| by apply: ltnW.
have Px : ~~ connectedb [set: rem_edges (star x)].
  by apply/connectedP; exact: star_cut.
have lex : #|star x| <= #|G|.-1.
  by rewrite card_star -ltnS prednK ?deg_lt_card // ltnW.
have [F /connectedP nF E] := @eq_bigminn_cond _
  (fun F : {set {set G}} => ~~ connectedb [set: rem_edges F])
  (fun F => #|F|) _ _ Px lex.
by exists F; rewrite // /econnectivity E.
Qed.

(** The edge connectivity is at most the minimum degree. *)
Lemma econnectivity_leq_mindeg : λ(G) <= δ(G).
Proof.
have [G1|leG1] := ltnP 1 #|G|.
  have [x ->] := eq_mindeg (ltnW G1).
  by rewrite -card_star; apply/econnectivity_cut/star_cut.
by apply: leq_trans econnectivity_leq_card _; case: #|G| leG1 => [|[]].
Qed.

(** The vertex connectivity is at most the size of any edge cut. *)
Lemma vconnectivity_cut F : ~ connected [set: rem_edges F] -> κ(G) <= #|F|.
Proof.
(* If deleting [F] disconnects [G] into [X] and [~: X], then either [G]
contains all edges between [X] and [~: X], or some [x \in X] and [y \notin
X] are not adjacent. In the latter case, choosing for each edge of [F] an
end distinct from [x] and [y] yields an [xy]-separator. *)
move=> nconF; pose G' := rem_edges F.
have : ~~ [forall x0 : G', forall y0 : G', connect (--) x0 y0].
  apply/negP => /forallP H; apply: nconF; apply: connectedTI => u v.
  by move/forallP: (H u).
case/forallPn => x0 /forallPn [y0 x0Ny0].
pose X : {set G} := [set z | connect (@sedge G') x0 z].
have x0X : x0 \in X by rewrite inE connect0.
have y0X : y0 \notin X by rewrite inE.
have crossF u v : u \in X -> v \notin X -> u -- v -> [set u; v] \in F.
  move=> uX vX uv; apply: contraNT vX => uvF; move: uX; rewrite !inE => uX.
  by apply: connect_trans uX (connect1 _); rewrite /= uv uvF.
pose P := [set p : G * G | [&& p.1 \in X, p.2 \notin X & p.1 -- p.2]].
have lePF : #|P| <= #|F|.
  rewrite -(@card_in_imset _ _ (fun p : G * G => [set p.1; p.2])).
    apply/subset_leq_card/subsetP => _ /imsetP [[u v] + ->].
    by rewrite inE => /and3P [uX vX uv]; exact: crossF.
  move=> [u v] [u' v']; rewrite !inE /= => /and3P [uX _ _] /and3P [_ v'X _].
  by case/doubleton_eq_iff => [[-> ->] //|[uv' _]]; rewrite -uv' uX in v'X.
have [allP|] :=
  boolP [forall p : G * G, (p.1 \in X) && (p.2 \notin X) ==> p.1 -- p.2].
  have /subset_leq_card : setX X (~: X) \subset P.
    apply/subsetP => -[u v]; rewrite in_setX in_setC [_ \in P]inE /= => uvX.
    by have := implyP (forallP allP (u, v)) uvX; case/andP: uvX => -> -> ->.
  rewrite cardsX => /leq_trans/(_ lePF); apply: leq_trans.
  apply: leq_trans (vconnectivity_leq_card G) _; rewrite -(cardsC X).
  have X0 : 0 < #|X| by apply/card_gt0P; exists x0.
  have CX0 : 0 < #|~: X| by apply/card_gt0P; exists y0; rewrite inE.
  case: #|X| X0 => // a _; case: #|~: X| CX0 => // b _.
  by rewrite addSn /= mulSn mulnS [a + _]addnC leq_add2l leq_addr.
case/forallPn => -[x y]; rewrite negb_imply /= => /andP [/andP [xX yX] xNy].
pose f (p : G * G) := if p.1 == x then p.2 else p.1.
pose T := f @: P.
have xT : x \notin T.
  apply/imsetP => -[[u v]]; rewrite [_ \in P]inE /f /= => /and3P [uX vX uv].
  case: ifP => [_ xv|uDx xu]; first by rewrite -xv xX in vX.
  by rewrite xu eqxx in uDx.
have yT : y \notin T.
  apply/imsetP => -[[u v]]; rewrite [_ \in P]inE /f /= => /and3P [uX vX uv].
  case: ifP => [/eqP ux yv|_ yu]; first by rewrite -ux yv uv in xNy.
  by rewrite yu uX in yX.
have closedX u v : u \in X -> u \notin T -> v \notin T -> u -- v -> v \in X.
  move=> uX uT vT uv; apply: contraNT vT => vX.
  have uvP : (u, v) \in P by rewrite [_ \in P]inE /= uX vX uv.
  move: (imset_f f uvP); rewrite /f /=.
  by case: ifP => // _ uT'; rewrite uT' in uT.
have clX : closed (restrict [predC T] edge_rel) (mem X).
  move=> u v /= /andP [/andP [uT vT] uv]; apply/idP/idP => [uX|vX].
    exact: closedX uX uT vT uv.
  by apply: closedX vX vT uT _; rewrite sg_sym.
have sepT : separates x y T.
  apply/separatesP; apply: contraT => /separatesP /(separatesNE xT yT).
  by move=> /(closed_connect clX); rewrite (negbTE yX) xX.
apply: leq_trans (vconnectivity_vseparator (separates_vseparator sepT)) _.
exact: leq_trans (leq_imset_card _ _) lePF.
Qed.

(** The vertex connectivity is at most the edge connectivity. *)
Theorem vconnectivity_leq_econnectivity : κ(G) <= λ(G).
Proof.
have [G1|leG1] := ltnP 1 #|G|.
  by have [F /vconnectivity_cut le_F <-] := econnectivity_witness G1.
by apply: leq_trans (vconnectivity_leq_card G) _; case: #|G| leG1 => [|[]].
Qed.

End EConnectivity.

(** Whitney's inequality: the vertex connectivity is at most the edge
connectivity, which is at most the minimum degree. *)
Corollary connectivity_leq_mindeg (G : sgraph) : κ(G) <= λ(G) <= δ(G).
Proof.
by rewrite vconnectivity_leq_econnectivity econnectivity_leq_mindeg.
Qed.
