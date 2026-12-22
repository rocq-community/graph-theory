From mathcomp Require Import all_boot.
From GraphTheory Require Import preliminaries digraph sgraph.

Set SsrOldRewriteGoalsOrder.  (* change Set to Unset when porting the file, then remove the line when requiring MathComp >= 2.6 *)
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Set Bullet Behavior "Strict Subproofs".

(** * Degrees in Simple Graphs *)

Section Degree.
Variable G : sgraph.
Implicit Types (x y : G).

(** The degree of [x] *)
Definition deg x := #|N(x)|.

(** The minimum degree, [0] on the empty graph *)
Definition mindeg := \big[minn/#|G|]_(x : G) deg x.

(** The maximum degree, [0] on the empty graph *)
Definition maxdeg := \max_(x : G) deg x.

Lemma deg_lt_card x : deg x < #|G|.
Proof.
rewrite /deg -[#|G|]cardsT; apply/proper_card/properP; split => //.
by exists x; rewrite ?inE ?sg_irrefl.
Qed.

Lemma geq_mindeg x : mindeg <= deg x.
Proof. exact: geq_bigminn_cond. Qed.

Lemma mindeg0 : #|G| = 0 -> mindeg = 0.
Proof. by move=> G0; apply/eqP; rewrite -leqn0 -G0; exact: bigminn_le_id. Qed.

Lemma eq_mindeg : 0 < #|G| -> {x | mindeg = deg x}.
Proof.
move=> /card_gt0P/sigW [x0 _]; rewrite /mindeg.
have [x _ ->] := eq_bigminn_cond (isT : predT x0) (ltnW (deg_lt_card x0)).
by exists x.
Qed.

Lemma leq_maxdeg x : deg x <= maxdeg.
Proof. exact: leq_bigmax. Qed.

Lemma eq_maxdeg : 0 < #|G| -> {x | maxdeg = deg x}.
Proof. exact: eq_bigmax. Qed.

Lemma maxdeg_lt_card : 0 < #|G| -> maxdeg < #|G|.
Proof. by case/eq_maxdeg => x ->; exact: deg_lt_card. Qed.

Lemma mindeg_le_maxdeg : mindeg <= maxdeg.
Proof.
case: (posnP #|G|) => [/mindeg0->|/eq_mindeg [x ->]] //; exact: leq_maxdeg.
Qed.

(** The edges at [x] *)

Definition star x := [set [set x; y] | y in N(x)].

Lemma card_star x : #|star x| = deg x.
Proof.
rewrite /star /deg card_in_imset // => y z; rewrite !inE => xy xz E.
have /set2P [yx|//] : y \in [set x; z] by rewrite -E set22.
by rewrite yx sg_irrefl in xy.
Qed.

(** The handshake lemma and its corollary *)

Lemma sum_deg : \sum_(x in G) deg x = 2 * #|E(G)|.
Proof. by rewrite edges_sum_degrees. Qed.

Lemma even_card_odd_deg : ~~ odd #|[set x | odd (deg x)]|.
Proof. by rewrite odd_card_odd sum_deg mul2n odd_double. Qed.

Lemma mindeg_card : mindeg * #|G| <= 2 * #|E(G)|.
Proof.
rewrite -sum_deg mulnC -sum_nat_const.
by apply: leq_sum => x _; exact: geq_mindeg.
Qed.

End Degree.

(** In a graph with at least two vertices, deleting the edges at [x]
disconnects [G]. *)
Lemma star_cut (G : sgraph) (x : G) :
  1 < #|G| -> ~ connected [set: rem_edges (star x)].
Proof.
move=> G1 /connectedTE conn.
have [z zDx] : exists z, z != x.
  have /card_gt1P [a [b [_ _ aDb]]] := G1.
  by case: (eqVneq a x) => [ax|]; [exists b; rewrite -ax eq_sym|exists a].
case/connectP: (conn x z) => -[/= _ zx|w s /= /andP [xw _] _].
  by rewrite zx eqxx in zDx.
by case/andP: xw => xw; rewrite (@imset_f _ _ (fun y => [set x; y])) ?inE.
Qed.

(** Notations for the minimum and maximum degrees *)
Notation "δ( G )" := (mindeg G) (format "δ( G )").
Notation "Δ( G )" := (maxdeg G) (format "Δ( G )").

(** The edges of [G] are at most those inside [N(x)] plus the degrees of the
vertices outside [N(x)]. *)
Lemma card_edge_opn (G : sgraph) (x : G) :
  #|E(G)| <= #|E(induced N(x))| + \sum_(y in ~: N(x)) deg y.
Proof.
have leS : #|\bigcup_(y in ~: N(x)) star y| <= \sum_(y in ~: N(x)) deg y.
  elim/big_rec2: _ => [|y n U _ leU]; first by rewrite cards0.
  exact: leq_trans (leq_card_setU _ _) (leq_add (eq_leq (card_star y)) leU).
pose f (e : {set induced N(x)}) := val @: e.
apply: leq_trans (leq_add (leq_imset_card f _) leS).
apply: leq_trans (leq_card_setU _ _); apply/subset_leq_card/subsetP => e.
case/edgesP => u [v [-> uv]].
have [uN|uN] := boolP (u \in N(x)); last first.
  apply/setUP; right; apply/bigcupP; exists u; first by rewrite inE.
  by apply/imsetP; exists v; rewrite ?inE.
have [vN|vN] := boolP (v \in N(x)); last first.
  apply/setUP; right; apply/bigcupP; exists v; first by rewrite inE.
  by apply/imsetP; exists u; rewrite ?inE 1?sgP // setUC.
apply/setUP; left; apply/imsetP; exists [set Sub u uN; Sub v vN].
  by rewrite in_edges induced_edge.
by rewrite /f imsetU1 imset_set1.
Qed.
