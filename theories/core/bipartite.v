From mathcomp Require Import all_boot.
From GraphTheory Require Import preliminaries digraph sgraph distance.
From GraphTheory Require Import connectivity.

Set SsrOldRewriteGoalsOrder.  (* change Set to Unset when porting the file,
  then remove the line when requiring MathComp >= 2.6 *)
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Set Bullet Behavior "Strict Subproofs".

(** * Bipartite Graphs

A graph is bipartite iff it has no cycle of odd length. For the hard
direction, we take the vertices at odd distance from a root. *)

(** ** Bipartite graphs are the graphs without odd cycles *)

(** A graph is bipartite if some set of vertices [A] is a bipartition:
every edge joins a vertex in [A] to a vertex outside [A]. *)
Definition bipartite (G : sgraph) := exists A : {set G}, bipartition A.

Section Bipartite.
Variable G : sgraph.
Implicit Types (x y : G).

(** If there is no odd cycle, the vertices at odd distance from the root of
their component form a bipartition. *)
Lemma bipartition_odd_dist :
  (forall s : seq G, ucycle (--) s -> ~~ odd (size s)) ->
  bipartition [set x : G | odd (dist (root (--) x) x)].
Proof.
move=> no_odd x y xy; rewrite !inE.
have /(rootP (@sconnect_sym G)) -> : connect (--) x y by exact: connect1.
set r := root (--) y.
have [p _ Ep] : exists2 p : Path r x, irred p & size (tail p) = dist r x.
  apply: shortest_path; rewrite sconnect_sym.
  by rewrite (connect_trans (connect1 xy)) ?connect_root.
have [q _ Eq] : exists2 q : Path r y, irred q & size (tail q) = dist r y.
  by apply: shortest_path; rewrite sconnect_sym connect_root.
pose W := pcat p (pcat (edgep xy) (prev q)).
have cW : cycle (--) (tail W).
  by have /andP[pW /eqP lW] := valP W; rewrite (cycle_path r) lW.
have : ~~ odd (size (tail W)).
  by apply/negP => /(odd_cycle_ucycle cW) [s /no_odd/negP].
rewrite /tail /= !size_cat /= size_rev size_belast -/(tail p) -/(tail q) Ep Eq.
by rewrite addnS /= oddD; case: (odd _) (odd _) => -[].
Qed.

(** A graph is bipartite iff it has no cycle without repeated vertices
of odd length. *)
Theorem bipartite_odd_ucycle :
  bipartite G <-> (forall s : seq G, ucycle (--) s -> ~~ odd (size s)).
Proof.
split=> [[A bipA] s /andP[cyc_s _]|/bipartition_odd_dist bipA].
- exact: bipartition_cycle bipA cyc_s.
- by exists [set x : G | odd (dist (root (--) x) x)].
Qed.

(** A graph is bipartite iff it has no closed walk of odd length. *)
Theorem bipartite_odd_cycle :
  bipartite G <-> (forall s : seq G, cycle (--) s -> ~~ odd (size s)).
Proof.
split=> [[A bipA] s|no_odd]; first exact: bipartition_cycle bipA.
by apply/bipartite_odd_ucycle => s /andP[cyc_s _]; exact: no_odd.
Qed.

End Bipartite.
