From mathcomp Require Import all_boot.
From GraphTheory Require Import preliminaries digraph sgraph dom coloring.
From GraphTheory Require Import degree.

Set SsrOldRewriteGoalsOrder.  (* change Set to Unset when porting the file,
  then remove the line when requiring MathComp >= 2.6 *)
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Set Bullet Behavior "Strict Subproofs".

(** * Ramsey's Theorem and Turán's Theorem

Ramsey: a large enough graph has a large clique or a large stable set.
Turán: a graph without a clique of size [r.+1] has at most
[(r - 1) n^2 / 2r] edges, and Mantel's theorem is the case [r = 2]. *)

(** ** Ramsey's theorem *)

(** A set of at least ['C(s + t, s)] vertices contains a clique of size
[s + 1] or a stable set of size [t + 1]. *)
Theorem ramsey_set (G : sgraph) (A : {set G}) s t :
  'C(s + t, s) <= #|A| -> s < ω(A) \/ t < α(A).
Proof.
elim: s t A => [|s IHs] t A.
  by rewrite bin0 card_gt0 => A0; left; rewrite lt0n omega_eq0.
elim: t A => [|t IHt] A.
  by rewrite addn0 binn card_gt0 => A0; right; rewrite lt0n alpha_eq0.
rewrite addSn binS -addSnnS => leCA.
have [x xA] : exists x, x \in A.
  apply/set0Pn; rewrite -card_gt0 (leq_trans _ leCA) //.
  by rewrite addn_gt0 bin_gt0 leq_addr.
have cardA : #|A| = (#|N(x) :&: A| + #|A :\ x :\: N(x)|).+1.
  rewrite (cardsD1 x A) xA -(cardsID N(x) (A :\ x)) add1n.
  suff -> : (A :\ x) :&: N(x) = N(x) :&: A by [].
  apply/setP => y; rewrite !inE andbC.
  by case: eqVneq => // ->; rewrite sg_irrefl.
have [leN|ltN] := leqP 'C(s.+1 + t, s) #|N(x) :&: A|.
  case: (IHs t.+1 (N(x) :&: A)); first by rewrite -addSnnS.
    by left; exact: leq_trans (omega_opn xA).
  by move=> lta; right; exact: leq_trans lta (sub_alpha (subsetIr _ _)).
case: (IHt (A :\ x :\: N(x))).
- rewrite -(leq_add2r 'C(s.+1 + t, s)) (leq_trans leCA) // cardA -addSn addnC.
  by rewrite leq_add2l.
- move=> ltw; left; apply: leq_trans ltw (sub_omega _).
  exact: subset_trans (subsetDl _ _) (subsetDl _ _).
- by right; exact: leq_trans (alpha_opn xA).
Qed.

(** Ramsey's theorem: a graph with at least ['C(s + t - 2, s - 1)]
vertices has a clique of size [s] or a stable set of size [t]. *)
Theorem Ramsey (G : sgraph) s t :
  0 < s -> 0 < t -> 'C(s + t - 2, s - 1) <= #|G| -> s <= ω(G) \/ t <= α(G).
Proof.
case: s t => [|s] [|t] // _ _; rewrite addSn addnS !subSS !subn0 -cardsT.
by rewrite -omegaT -alphaT; exact: ramsey_set.
Qed.

(** A triangle-free graph on at least 6 vertices has a stable set of size 3. *)
Lemma ramsey33 (G : sgraph) : 6 <= #|G| -> 3.-clique_free G -> 3 <= α(G).
Proof.
move=> G6 noK; have [le3|//] := @Ramsey G 3 3 isT isT G6.
by move: noK; rewrite /clique_free ltnNge le3.
Qed.

(** The bound 6 is sharp: the 5-cycle is triangle-free with no stable set of
size 3. *)
Lemma ramsey33_sharp :
  exists G : sgraph, [/\ #|G| = 5, 3.-clique_free G & α(G) < 3].
Proof.
by exists (cycle_graph 5);
  rewrite /clique_free card_cycle_graph omega_cycle_graph // alpha_cycle_graph.
Qed.

(** ** Turán's theorem *)

(** The arithmetic step of the induction in Turán's theorem. *)
Fact turan_arith p d k e m :
  m <= e + k * d -> 2 * p.+1 * e <= p * d ^ 2 ->
  2 * p.+2 * m <= p.+1 * (d + k) ^ 2.
Proof.
move=> hm he; rewrite -(leq_pmul2l (ltn0Sn p)) mulnCA.
apply: (@leq_trans (2 * p.+2 * (p.+1 * (e + k * d)))).
  by rewrite leq_pmul2l ?muln_gt0 // leq_pmul2l.
apply: (@leq_trans (p.+2 * (p * d ^ 2) + 2 * p.+2 * (p.+1 * k * d))).
  rewrite [p.+1 * _]mulnDr mulnDr -[p.+1 * k * d]mulnA leq_add2r.
  by rewrite [2 * p.+2]mulnC -mulnA leq_pmul2l // mulnA.
have eL : p.+2 * (p * d ^ 2) + 2 * p.+2 * (p.+1 * k * d) =
    p.+2 * p * d ^ 2 + 2 * p.+1 * (p.+1 * k * d) + 2 * (p.+1 * k * d).
  by rewrite mulnA -addnA -mulnDl -mulnSr.
have eR : p.+1 * (p.+1 * (d + k) ^ 2) =
    p.+2 * p * d ^ 2 + 2 * p.+1 * (p.+1 * k * d) + ((p.+1 * k) ^ 2 + d ^ 2).
  have sqS : p.+1 ^ 2 = (p.+2 * p).+1.
    by rewrite -mulnn mulSn mulnSr mulSn -addnS addnA addnC.
  rewrite mulnA mulnn -expnMn mulnDr sqrnD expnMn sqS mulSn.
  rewrite [p.+1 * d * _]mulnC [_ * (p.+1 * d)]mulnCA [2 * (p.+1 * _)]mulnA.
  move: (p.+2 * p * d ^ 2) (2 * p.+1 * _) ((p.+1 * k) ^ 2) => A B C.
  by rewrite [d ^ 2 + A]addnC -!addnA [d ^ 2 + _]addnC [C + B]addnC -addnA.
by rewrite eL eR leq_add2l; exact: nat_Cauchy.
Qed.

(** Turán's theorem: a graph with no clique of size [r + 1] has at most
[(r - 1) n^2 / 2r] edges. *)
Theorem Turan (G : sgraph) r :
  r.+1.-clique_free G -> 2 * r * #|E(G)| <= r.-1 * #|G| ^ 2.
Proof.
rewrite /clique_free ltnS.
elim: r G => [|r IH] G leGr; first by rewrite muln0 mul0n.
have [->|[e eE]] := set_0Vmem E(G); first by rewrite cards0 muln0.
have [u [v [_ uv]]] := edgesP _ eE.
case: r IH leGr => [|r] IH leGr.
  by have := omega_gt1 uv; rewrite ltnNge leGr.
have [|x Dx] := @eq_maxdeg G; first by apply/card_gt0P; exists u.
have := IH _ (leq_trans (omega_induced_opn x) leGr); rewrite card_sig => leH.
rewrite -(subnKC (ltnW (deg_lt_card x))) /=; apply: turan_arith leH.
apply: leq_trans (card_edge_opn x) _; rewrite leq_add2l.
apply: (@leq_trans (\sum_(y in ~: N(x)) Δ(G))).
  by apply: leq_sum => y _; exact: leq_maxdeg.
by rewrite sum_nat_const Dx cardsCs setCK.
Qed.

(** Mantel's theorem: a triangle-free graph has at most [n^2 / 4] edges. *)
Corollary Mantel (G : sgraph) : 3.-clique_free G -> #|E(G)| <= #|G| ^ 2 %/ 4.
Proof.
by move=> /Turan; rewrite mul1n leq_divRL // mulnC.
Qed.
