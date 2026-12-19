From mathcomp Require Import all_boot.
From GraphTheory Require Import preliminaries digraph sgraph degree.

Set SsrOldRewriteGoalsOrder.  (* change Set to Unset when porting the file,
  then remove the line when requiring MathComp >= 2.6 *)
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Set Bullet Behavior "Strict Subproofs".

(** * Distance and Diameter

[dist x y] is the length of a shortest path from [x] to [y], and
[#|G|] if there is none. [diam G] is the largest distance in [G]. *)

Section Distance.
Variable G : sgraph.
Implicit Types (x y z : G).

(** [dist x y] is the length of a shortest path from [x] to [y], or
[#|G|] if there is none. *)
Definition dist x y := \big[minn/#|G|]_(p : IPath x y) size (tail p).

(** The distance between two vertices is at most [#|G|]. *)
Lemma dist_leq_card x y : dist x y <= #|G|.
Proof. exact: bigminn_le_id. Qed.

(** The distance from [x] to [y] is at most the length of any path
from [x] to [y]. *)
Lemma dist_leq_size x y (p : Path x y) : dist x y <= size (tail p).
Proof.
case: p => p pth_p; case/pathp_shorten: (pth_p) => p' [pth_p' uniq_p' sub_p'].
have Up : upath x y p' by rewrite /upath uniq_p'.
pose q := Build_IPath (upath_irred Up).
rewrite /dist (leq_trans (geq_bigminn_cond _ _ (isT : predT q))) //=.
by apply: uniq_leq_size sub_p'; case/andP: uniq_p'.
Qed.

(** The distance between two unconnected vertices is [#|G|]. *)
Lemma dist_eq_card x y : ~~ connect (--) x y -> dist x y = #|G|.
Proof.
move=> Nxy; rewrite /dist (eq_bigl xpred0) ?big_pred0_eq // => p.
by apply: contraNF Nxy => _; exact: Path_connect p.
Qed.

(** Two connected vertices are joined by an irredundant path whose
length is their distance. *)
Lemma shortest_path x y :
  connect (--) x y -> exists2 p : Path x y, irred p & size (tail p) = dist x y.
Proof.
case/connect_irredP => p Ip; rewrite /dist.
have [q _ ->] := eq_bigminn_cond (F := fun q : IPath x y => size (tail q))
  (isT : predT (Build_IPath Ip)) (ltnW (irred_size Ip)).
by exists (ival q).
Qed.

(** [dist_spec x y] describes [dist x y]: the length of an irredundant
path from [x] to [y], or [#|G|] if they are not connected. *)
Variant dist_spec x y : bool -> nat -> Prop :=
| DistPath (p : Path x y) of irred p : dist_spec x y true (size (tail p))
| DistNone : dist_spec x y false #|G|.

(** Case analysis on [dist x y]: the length of an irredundant path, or
[#|G|] if [x] and [y] are not connected. *)
Lemma distP x y : dist_spec x y (connect (--) x y) (dist x y).
Proof.
have [|/dist_eq_card ->] := boolP (connect (--) x y); last exact: DistNone.
by case/shortest_path => p Ip <-; exact: DistPath.
Qed.

(** The distance between two vertices is below [#|G|] iff they are
connected. *)
Lemma dist_ltn_card x y : (dist x y < #|G|) = connect (--) x y.
Proof. by case: distP => [p /irred_size|]; rewrite ?ltnn. Qed.

(** The distance from [x] to itself is 0. *)
Lemma distxx x : dist x x = 0.
Proof. by apply/eqP; rewrite -leqn0; exact: dist_leq_size (idp x). Qed.

(** The distance between two vertices is 0 iff they are equal. *)
Lemma dist_eq0 x y : (dist x y == 0) = (x == y).
Proof.
have [->|xNy] := eqVneq x y; first by rewrite distxx.
case: distP => [[[|//] pxy] _|]; first by rewrite (pathp_nil pxy) eqxx in xNy.
by apply/negbTE; rewrite -lt0n; apply/card_gt0P; exists x.
Qed.

(** The distance is symmetric. *)
Lemma distC x y : dist x y = dist y x.
Proof.
suff W u v : dist v u <= dist u v by apply/eqP; rewrite eqn_leq !W.
case: (distP u v) => [p _|]; last exact: dist_leq_card.
by apply: leq_trans (dist_leq_size (prev p)) _;
  rewrite /tail /= size_rev size_belast.
Qed.

(** The distance satisfies the triangle inequality. *)
Lemma leq_distD y x z : dist x z <= dist x y + dist y z.
Proof.
have le_xz := dist_leq_card x z.
case: (distP x y) => [p _|]; last by rewrite (leq_trans le_xz) ?leq_addr.
case: (distP y z) => [q _|]; last by rewrite (leq_trans le_xz) ?leq_addl.
by apply: leq_trans (dist_leq_size (pcat p q)) _; rewrite /tail /= size_cat.
Qed.

(** The distance between two vertices is 1 iff they are adjacent. *)
Lemma dist_eq1 x y : (dist x y == 1) = x -- y.
Proof.
apply/idP/idP => [|xy]; last first.
  by rewrite eqn_leq (dist_leq_size (edgep xy)) lt0n dist_eq0 sg_edgeNeq.
have [<-|xNy] := eqVneq x y; first by rewrite distxx.
case: distP => [[[|z [|//]] pxy] //= _|G1].
  by move: pxy; rewrite pathp_cons => /andP[xz /pathp_nil <-].
have /card_le1_eqP xy : #|G| <= 1 by rewrite (eqP G1).
by rewrite (xy x y) ?eqxx in xNy.
Qed.

(** A vertex [z] of a shortest path from [x] to [y] satisfies
[dist x z < dist x y], unless [z] is [y]. *)
Lemma dist_mem_shortest x y (p : Path x y) z :
  size (tail p) = dist x y -> z \in p -> dist x z + (z != y) <= dist x y.
Proof.
move=> <- /psplitP [p1 p2]; rewrite /tail /= size_cat leq_add ?dist_leq_size //.
case: p2 => -[|u s] pzy /=; last by case: (z != y).
by rewrite (pathp_nil pzy) eqxx.
Qed.

(** Every vertex [y != x] connected to [x] has a neighbor one step closer
to [x]. *)
Lemma dist_parent x y :
  connect (--) x y -> x != y -> exists2 z, y -- z & (dist x z).+1 = dist x y.
Proof.
rewrite sconnect_sym eq_sym => /shortest_path [p _ Ep] yNx.
have [z [yz [p' [Ep' _]]]] := splitL p yNx; exists z => //.
rewrite ![dist x _]distC; apply/eqP; rewrite eqn_leq -{1}Ep Ep' /tail /= ltnS.
rewrite dist_leq_size /=; apply: leq_trans (leq_distD z y x) _.
by rewrite (eqP (_ : dist y z == 1)) ?dist_eq1.
Qed.

(** [diam] is the largest distance between two vertices of [G]. *)
Definition diam := \max_(x : G) \max_(y : G) dist x y.

(** The distance between two vertices is at most [diam]. *)
Lemma leq_diam x y : dist x y <= diam.
Proof. exact: leq_trans (leq_bigmax y) (leq_bigmax x). Qed.

(** [diam] is at most [n] iff every distance is at most [n]. *)
Lemma diam_leqP n : reflect (forall x y, dist x y <= n) (diam <= n).
Proof.
apply: (iffP idP) => [le_n x y|le_n].
  exact: leq_trans (leq_diam x y) _.
by apply/bigmax_leqP => x _; apply/bigmax_leqP => y _.
Qed.

(** In a non-empty graph, [diam] is the distance between some two
vertices. *)
Lemma eq_diam : 0 < #|G| -> exists x y, diam = dist x y.
Proof.
move=> G_gt0; rewrite /diam.
have [x ->] := eq_bigmax (fun x => \max_(y : G) dist x y) G_gt0.
by have [y ->] := eq_bigmax (dist x) G_gt0; exists x, y.
Qed.

(** A non-empty connected graph has [diam] below [#|G|]. *)
Lemma diam_ltn_card : 0 < #|G| -> connected [set: G] -> diam < #|G|.
Proof.
move=> /eq_diam [x [y ->]] /connectedTE conn_G.
by rewrite dist_ltn_card conn_G.
Qed.

End Distance.
