From mathcomp Require Import all_boot.
From GraphTheory Require Import preliminaries digraph sgraph treewidth minor.
From GraphTheory Require Import forest dom partition coloring degree.
From GraphTheory Require Import treewidth_number.

Set SsrOldRewriteGoalsOrder.  (* change Set to Unset when porting the file,
  then remove the line when requiring MathComp >= 2.6 *)
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Set Bullet Behavior "Strict Subproofs".

(** * Greedy Colorings and Degeneracy

If every non-empty subset of [A] has a vertex with at most [k]
neighbors in it, then [χ(A) <= k.+1]. Hence [χ(G) <= Δ(G).+1] and
[χ(G) <= (treewidth G).+1], and graphs without [K_4] minor are
3-colorable. *)

(** A set [A] of vertices is [k]-degenerate if every non-empty subset [B]
of [A] has a vertex with at most [k] neighbors in [B]. *)
Definition degenerate (G : sgraph) (k : nat) (A : {set G}) :=
  forall B : {set G}, B \subset A -> B != set0 ->
    exists2 x, x \in B & #|N(x) :&: B| <= k.
Notation "k .-degenerate" := (degenerate k)
  (at level 2, format "k .-degenerate").

Section Greedy.
Variable G : sgraph.
Implicit Types (A B : {set G}) (x : G) (k : nat).

(** Adding [x] to [A] needs at most [χ(A)] colors or one more than the
number of neighbors of [x] in [A], whichever is larger. *)
Lemma chiU1 A x : χ(x |: A) <= maxn χ(A) #|N(x) :&: A|.+1.
Proof.
have [xA|xNA] := boolP (x \in A); first by rewrite (setU1_mem xA) leq_maxl.
case: (chiP A) => P colP _; have [partP _] := coloring_stabsetP _ _ colP.
have [/existsP[S /andP[SP disS]]|] :=
  boolP [exists S in P, [disjoint S & N(x)]].
- have SA := partitionS partP SP.
  have stS : stable (x |: S).
    have /andP[_ /forall_inP/(_ S SP)/stableP stS] := colP.
    apply/stableP => u v /setU1P[->|uS] /setU1P[->|vS];
      [by rewrite sg_irrefl| | |exact: stS].
      by rewrite -in_opn (disjointFr disS).
    by rewrite sg_sym -in_opn (disjointFr disS).
  have disS' : [disjoint x |: S & A :\: S].
    rewrite disjointsU ?disjoints1 ?inE ?(negPf xNA) ?andbF //.
    by rewrite disjoint_sym disjoints_subset subsetDr.
  have := coloringU1 stS (setU1_neq x S) (coloringD1 colP SP) disS'.
  rewrite -setUA [S :|: _]setUC setDK // => /color_bound/leq_trans; apply.
  apply: leq_trans (leq_maxl _ _).
  by rewrite cardsU1 (cardsD1 S P) SP; case: (_ \in _).
- rewrite negb_exists_in => /forall_inP meet.
  apply: leq_trans (chiD1 (x |: A) (stable1 x)) _; rewrite setU1K //.
  apply: leq_trans (leq_maxr _ _); rewrite ltnS.
  apply: leq_trans (color_bound colP) _.
  pose f S := odflt x [pick y in S :&: N(x)].
  have fP S : S \in P -> f S \in S :&: N(x).
    move=> /meet; rewrite -setI_eq0 /f.
    by case: pickP => // h /set0Pn[y]; rewrite h.
  have injf : {in P &, injective f}.
    move=> S1 S2 /[dup] S1P /fP /setIP[yS1 _] /[dup] S2P /fP /setIP[yS2 _] eqf.
    have tP := partition_trivIset partP.
    by rewrite -(def_pblock tP S1P yS1) -(def_pblock tP S2P yS2) eqf.
  rewrite -(card_in_imset injf); apply/subset_leq_card/subsetP.
  move=> _ /imsetP[S SP ->].
  have /setIP[fS fN] := fP S SP.
  by rewrite inE fN (subsetP (partitionS partP SP)).
Qed.

(** A [k]-degenerate set [A] can be colored with [k.+1] colors. *)
Lemma degenerate_chi k A : k.-degenerate A -> χ(A) <= k.+1.
Proof.
elim/(size_ind (fun A : {set G} => #|A|)) : A => A IH degA.
have [->|An0] := eqVneq A set0; first by rewrite chi0.
have [x xA degx] := degA A (subxx A) An0.
rewrite -(setD1K xA); apply: leq_trans (chiU1 _ _) _; rewrite geq_max.
apply/andP; split.
- apply: IH => [|B subB]; first by rewrite (cardsD1 x A) xA.
  by apply: degA; apply: subset_trans subB (subsetDl _ _).
- rewrite ltnS; apply: leq_trans degx; apply/subset_leq_card.
  by rewrite setIS // subsetDl.
Qed.

(** The neighbors of [x] in [induced A] are its neighbors in [A]. *)
Lemma card_opn_induced A (x : induced A) : #|N(val x) :&: A| = #|N(x)|.
Proof.
rewrite -(card_imset _ val_inj); apply: eq_card => z.
apply/setIP/imsetP => [[xz zA]|[y xy ->]].
  by exists (Sub z zA) => //; rewrite !inE induced_edge /= -in_opn.
by split; [move: xy; rewrite !inE induced_edge|exact: valP].
Qed.

(** A non-empty set [A] has a vertex with [δ(induced A)] neighbors in [A]. *)
Lemma mindeg_induced A a : a \in A ->
  exists2 x, x \in A & #|N(x) :&: A| = δ(induced A).
Proof.
move=> aA; have [|x ->] := @eq_mindeg (induced A).
  by apply/card_gt0P; exists (Sub a aA).
by exists (val x); [exact: valP|exact: card_opn_induced].
Qed.

(** Greedy coloring: [Δ(G).+1] colors suffice. *)
Lemma chi_leq_maxdeg : χ(G) <= Δ(G).+1.
Proof.
rewrite -chiT; apply: degenerate_chi => B _ /set0Pn[x xB]; exists x => //.
by apply: leq_trans (leq_maxdeg x); rewrite /deg subset_leq_card ?subsetIl.
Qed.

End Greedy.

Section Treewidth.
Variable G : sgraph.

(** A vertex of bag [B t] that is in no bag of a neighbor of [t] has degree
less than [width B]. *)
Lemma decomp_deg_private (T : forest) (B : T -> {set G}) (t : T) (x : G) :
  sdecomp T G B -> x \in B t -> {in N(t), forall s, x \notin B s} ->
  deg x < width B.
Proof.
move=> decB xt xN.
have onlyt u : x \in B u -> u = t.
  move=> /(sbag_conn decB xt) /(closed_connect (a := pred1 t)).
  rewrite !inE eqxx => /(_ _)/esym/eqP; apply.
  move=> v w /=; rewrite -andbA => /and3P[xv xw vw].
  rewrite !inE; case: (eqVneq v t) vw xv => [->|vDt] vw xv.
    by move: xw; rewrite inE (negPf (xN w _)) // in_opn.
  case: (eqVneq w t) vw xw => // -> vw _; move: xv.
  by rewrite inE (negPf (xN v _)) // in_opn sg_sym.
apply: leq_trans (leq_bigmax t); apply/proper_card/properP; split.
  apply/subsetP => y; rewrite in_opn => /(sbag_edge decB)[u /andP[xu yu]].
  by rewrite -(onlyt u xu).
by exists x; rewrite // in_opn sg_irrefl.
Qed.

(** Every non-empty graph has a vertex whose degree is smaller than the
width of any of its tree decompositions. *)
Lemma decomp_deg (T : forest) (B : T -> {set G}) (x0 : G) :
  sdecomp T G B -> exists x : G, deg x < width B.
Proof.
elim/(size_ind (fun T : forest => #|T|)) : T B => T IH B decB.
have merge s t : s != t -> s -- t \/ N(t) = set0 -> B t \subset B s ->
    exists x : G, deg x < width B.
  move=> sDt st Bts.
  have [T' [B' [decB' wB' ltT]]] := smerge2_decomp decB sDt st Bts.
  by have [x ltx] := IH T' ltT B' decB'; exists x; exact: leq_trans ltx wB'.
have [t0 x0t0] := sbag_cover decB x0; have [t tN] := forest_leaf t0.
have [/exists_inP[x xt /forall_inP xN]|] :=
  boolP [exists x in B t, [forall s in N(t), x \notin B s]].
  by exists x; exact: decomp_deg_private xt xN.
rewrite negb_exists_in => /forall_inP Bt.
have {}Bt x : x \in B t -> exists2 s, s \in N(t) & x \in B s.
  by move=> /Bt; rewrite negb_forall_in => /exists_inP[s ? /negPn]; exists s.
case: (set_0Vmem N(t)) => [N0|[s ts]].
- have Bt0 : B t = set0.
    apply/setP => x; rewrite inE; apply/negbTE/negP => /Bt[s].
    by rewrite N0 inE.
  apply: (merge t0 t); [|by right|by rewrite Bt0 sub0set].
  by apply: contraTneq x0t0 => ->; rewrite Bt0 inE.
- have st : s -- t by rewrite sg_sym -in_opn.
  apply: (merge s t); [by rewrite (sg_edgeNeq st)|by left|].
  apply/subsetP => x /Bt[s' s't xs']; suff <- : s' = s by [].
  exact: (card_le1_eqP tN).
Qed.

(** The minimum degree of a graph is at most its treewidth. *)
Lemma mindeg_leq_treewidth : δ(G) <= treewidth G.
Proof.
have [/mindeg0->//|/card_gt0P[x0 _]] := posnP #|G|.
have [T [B [decB wB]]] := treewidth_decomp G.
have [x ltx] := decomp_deg x0 decB.
by apply: leq_trans (geq_mindeg x) _; rewrite -ltnS (leq_trans ltx).
Qed.

End Treewidth.

(** Graphs of treewidth [k] are [k]-degenerate, hence [k.+1]-colorable. *)
Lemma chi_leq_treewidth (G : sgraph) : χ(G) <= (treewidth G).+1.
Proof.
rewrite -chiT; apply: degenerate_chi => A _ /set0Pn[a aA].
have [x xA Ex] := mindeg_induced aA; exists x; rewrite // Ex.
exact: leq_trans (mindeg_leq_treewidth _) (treewidth_induced A).
Qed.

(** Graphs without [K_4] minor are 3-colorable. *)
Lemma K4_free_chi (G : sgraph) : K4_free G -> χ(G) <= 3.
Proof.
by move=> /treewidth_K4_free tw2; apply: leq_trans (chi_leq_treewidth G) _.
Qed.
