From mathcomp Require Import all_boot.
From GraphTheory Require Import preliminaries digraph sgraph treewidth minor.
From GraphTheory Require Import distance.
From GraphTheory Require Import degree.

Set SsrOldRewriteGoalsOrder.  (* change Set to Unset when porting the file,
  then remove the line when requiring MathComp >= 2.6 *)
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Set Bullet Behavior "Strict Subproofs".

(** * Trees and Forests

A forest with [n] vertices and [c] components has [n - c] edges, and a
tree [n - 1]. Every connected graph has a spanning tree, and every
non-empty forest has a vertex of degree at most 1. *)

Section Count.
Variable G : sgraph.
Implicit Types (r x y z : G).

Let forest_parent r x y z : is_forest [set: G] -> connect (--) r x ->
  x -- y -> x -- z -> dist r y <= dist r x -> dist r z <= dist r x -> y = z.
Proof.
move=> forest_G rx; rewrite ![x -- _]sg_sym.
have P w (wx : w -- x) : dist r w <= dist r x ->
    exists p : Path r w, irred (pcat p (edgep wx)).
{ move=> le_wx; have rw : connect (--) r w.
    by apply: connect_trans rx (connect1 _); rewrite sg_sym.
  case/shortest_path : rw => p Ip Ep; exists p; rewrite irred_edgeR Ip andbT.
  apply: contraTN le_wx => /(dist_mem_shortest Ep).
  by rewrite eq_sym (sg_edgeNeq wx) addn1 -ltnNge. }
move=> yx zx /(P _ yx) [p Ip] /(P _ zx) [q Iq].
move: (forestT_unique forest_G Ip Iq).
move/(congr1 (fun s : Path r x => last r (belast r (val s)))).
by rewrite /= !cats1 !belast_rcons /= !path_last.
Qed.

Let parent x :=
  odflt x [pick y in N(x) | dist (root (--) x) y < dist (root (--) x) x].

Let roots := [set x : G | root (--) x == x].

Let root_connect x : connect (--) (root (--) x) x.
Proof. by rewrite sconnect_sym connect_root. Qed.

Let root_edge x y : x -- y -> root (--) x = root (--) y.
Proof. by move/connect1/(rootP (@sconnect_sym G)). Qed.

Let parentP x : root (--) x != x ->
  x -- parent x /\ dist (root (--) x) (parent x) < dist (root (--) x) x.
Proof.
rewrite /parent => rNx; case: pickP => [y /andP[]|]; first by rewrite inE.
have [y xy <-] := dist_parent (root_connect x) rNx.
by move=> /(_ y); rewrite inE xy ltnSn.
Qed.

Let card_roots : #|roots| = #|components [set: G]|.
Proof.
have eqT : restrict [set: G] (--) =2 (--) by move=> u v; rewrite /= !inE.
rewrite /components -n_comp_partition => [|u v|u v _]; last by rewrite !inE.
- by apply: eq_card => x; rewrite !inE /= andbT -(eq_root eqT x).
- by rewrite !(eq_connect eqT) sconnect_sym.
Qed.

Let parent_inj : {in ~: roots &, injective (fun x => [set x; parent x])}.
Proof.
move=> x y; rewrite !inE => rx ry /doubleton_eq_iff [[->] //|[xp yp]].
move: (parentP rx) (parentP ry); rewrite yp -xp => -[xy lt1] [_ lt2].
by rewrite (root_edge xy) in lt1; have := ltn_trans lt2 lt1; rewrite ltnn.
Qed.

Let parent_edges : [set [set x; parent x] | x in ~: roots] \subset E(G).
Proof.
apply/subsetP => _ /imsetP [x rx ->]; rewrite in_edges.
by move: rx; rewrite !inE => /parentP [].
Qed.

Let forest_parent_edges :
  is_forest [set: G] -> E(G) \subset [set [set x; parent x] | x in ~: roots].
Proof.
move=> forest_G; apply/subsetP => _ /edgesP [x [y [-> xy]]].
wlog le_yx : x y xy / dist (root (--) x) y <= dist (root (--) x) x => [W|].
  have [|/ltnW] := leqP (dist (root (--) x) y) (dist (root (--) x) x).
    exact: W.
  by rewrite (root_edge xy) setUC; apply: W; rewrite sg_sym.
have rx : root (--) x != x.
  by apply: contraTneq le_yx => ->; rewrite distxx leqn0 dist_eq0 sg_edgeNeq.
have [xp lt_px] := parentP rx.
rewrite (forest_parent forest_G (root_connect x) xy xp le_yx (ltnW lt_px)).
by apply: imset_f; rewrite !inE.
Qed.

(** A graph has at most as many vertices as edges and connected
components together. *)
Lemma card_edge_components : #|G| <= #|E(G)| + #|components [set: G]|.
Proof.
rewrite -card_roots -(cardsC roots) addnC leq_add2r.
by rewrite -(card_in_imset parent_inj) subset_leq_card ?parent_edges.
Qed.

(** In a forest, the vertices are exactly as many as the edges and
connected components together. *)
Lemma card_edge_forest :
  is_forest [set: G] -> #|E(G)| + #|components [set: G]| = #|G|.
Proof.
move=> forest_G; rewrite -card_roots -(cardsC roots) addnC; congr (_ + _).
apply/eqP; rewrite -(card_in_imset parent_inj) eqn_leq.
by rewrite !subset_leq_card ?parent_edges ?forest_parent_edges.
Qed.

End Count.

Section Trees.
Variable G : sgraph.

(** A graph with a vertex has at least one connected component. *)
Lemma card_components_gt0 (x : G) : 0 < #|components [set: G]|.
Proof.
by apply/card_gt0P; exists (component_of x); exact: component_of_components.
Qed.

(** A graph is connected iff it has at most one connected component. *)
Lemma connected_card_components :
  connected [set: G] <-> #|components [set: G]| <= 1.
Proof.
split=> [/connectedTE conn_G|le1].
- apply/card_le1_eqP => C D compC compD.
  have [x xC] := components_nonempty compC.
  have [y yD] := components_nonempty compD.
  rewrite (mem_component compC xC) (mem_component compD yD).
  apply/same_component/components_pblockP.
  by case/connect_irredP : (conn_G x y) => p _; exists p; apply/subsetP.
- apply: connectedTI => x y; move/card_le1_eqP : le1.
  move=> /(_ _ _ (component_of_components x) (component_of_components y)) E.
  have : y \in component_of x by rewrite -E in_component_of.
  by case/components_pblockP => p _; exact: Path_connect p.
Qed.

(** A tree with [n] vertices has [n - 1] edges. *)
Lemma card_edge_tree : is_tree [set: G] -> #|E(G)| = #|G|.-1.
Proof.
move=> [forest_G /connected_card_components c_le1].
have := card_edge_forest forest_G.
case: (posnP #|G|) => [-> /eqP|/card_gt0P [x _]].
  by rewrite addn_eq0 => /andP [/eqP->].
have -> : #|components [set: G]| = 1.
  by apply/eqP; rewrite eqn_leq c_le1 (card_components_gt0 x).
by rewrite addn1 => <-.
Qed.

(** A forest is a tree iff it has [n - 1] edges. *)
Lemma forest_treeP : is_forest [set: G] ->
  is_tree [set: G] <-> #|E(G)| = #|G|.-1.
Proof.
move=> forest_G; split; first exact: card_edge_tree.
move=> E_G; split => //; apply/connected_card_components.
move: (card_edge_forest forest_G); rewrite E_G.
case: #|G| => [|n] /= /eqP; first by rewrite add0n => /eqP->.
by rewrite -addn1 eqn_add2l => /eqP->.
Qed.

End Trees.

(** A forest with at least one node has a node of degree at most 1. *)
Lemma forest_leaf (T : forest) (t0 : T) : exists t : T, #|N(t)| <= 1.
Proof.
have T0 : 0 < #|T| by apply/card_gt0P; exists t0.
have [t Dt] := eq_mindeg T0; exists t; rewrite -/(deg t) -Dt -ltnS.
rewrite -(ltn_pmul2r T0) (leq_ltn_trans (mindeg_card T)) // ltn_pmul2l //.
rewrite -(card_edge_forest (@forest_is_forest T)) -{1}[#|E(T)|]addn0 ltn_add2l.
exact: card_components_gt0 t0.
Qed.

(** [T] is a spanning tree of [G]: a tree on the vertices of [G] whose
edges are edges of [G]. *)
Definition is_spanning_tree (T G : sgraph) :=
  [/\ subgraph T G, #|T| = #|G| & is_tree [set: T]].

Section SpanningTree.
Variable G : sgraph.

(** Every graph [G] has a spanning forest whose edges are among those
of [G] and whose components are those of [G]. *)

Let spanning_forest_rel : exists (e : rel G) (e_sym : symmetric e)
  (e_irr : irreflexive e),
  [/\ subrel e (--), is_forest [set: SGraph e_sym e_irr]
    & subrel (--) (connect e)].
Proof.
pose m (e : rel G) := #|[set p : G * G | p.1 -- p.2 & ~~ e p.1 p.2]|.
have [n] := ubnP (m rel0).
have forest0 : is_forest [set: SGraph (@rel0_sym G) (@rel0_irrefl G)].
  by apply: unique_forestT => x y [[|? ?] p] [[|? ?] q] //= _ _; apply: val_inj.
have sub0 : subrel (rel0 : rel G) (--) by [].
elim: n rel0 rel0_sym rel0_irrefl forest0 sub0 => // n IHn e e_sym e_irr.
move=> forest_e sub_e lt_n.
have [conn_e|] := boolP [forall x : G, forall y : G, x -- y ==> connect e x y].
  exists e, e_sym, e_irr; split => // x y xy.
  by move/forallP/(_ x)/forallP/(_ y)/implyP : conn_e; apply.
case/forallPn => x /forallPn [y]; rewrite negb_imply => /andP [xy Nxy].
apply: (IHn _ _ _ (@add_edge_is_forest (Forest forest_e) x y Nxy)).
  move=> u v /orP [/sub_e //|/orP [] /and3P [_ /eqP-> /eqP->] //].
  by rewrite sg_sym.
rewrite -ltnS; apply: leq_trans lt_n; apply/proper_card/properP; split.
  by apply/subsetP => -[u v]; rewrite !inE /= => /andP [-> /norP []].
exists (x, y); rewrite !inE /= xy ?eqxx ?(sg_edgeNeq xy) ?orbT //=.
by apply: contraNN Nxy; exact: connect1.
Qed.

(** A connected graph has a spanning tree. *)
Lemma connected_spanning_tree :
  connected [set: G] -> exists T : sgraph, is_spanning_tree T G.
Proof.
move=> /connectedTE conn_G.
have [e [e_sym [e_irr [sub_e forest_e conn_e]]]] := spanning_forest_rel.
exists (SGraph e_sym e_irr); split => //.
  by exists id => // x y /sub_e.
split => //; apply: connectedTI => x y.
exact: connect_sub conn_e _ _ (conn_G x y).
Qed.

(** A connected graph is a tree iff it has [n - 1] edges. *)
Lemma connected_treeP : connected [set: G] ->
  is_tree [set: G] <-> #|E(G)| = #|G|.-1.
Proof.
move=> conn_G; split; first exact: card_edge_tree.
move=> E_G; split => //.
have [e [e_sym [e_irr [sub_e forest_e conn_e]]]] := spanning_forest_rel.
pose T := SGraph e_sym e_irr.
have tree_T : is_tree [set: T].
  split => //; apply: connectedTI => x y.
  exact: connect_sub conn_e _ _ (connectedTE conn_G x y).
have ET : E(T) = E(G).
  apply/eqP; rewrite eqEcard (card_edge_tree tree_T) E_G leqnn andbT.
  apply/subsetP => _ /(@edgesP T) [x [y [-> xy]]].
  by rewrite (@in_edges G) sub_e.
have sub_GT : subgraph G T.
  by exists id => // x y xy _; rewrite -(@in_edges T) ET (@in_edges G).
apply/K3_free_forest => /(minor_trans (sub_minor sub_GT)).
exact/(K3_free_forest T).2/tree_T.1.
Qed.

End SpanningTree.
