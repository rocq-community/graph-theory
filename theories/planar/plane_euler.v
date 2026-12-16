From mathcomp Require Import all_boot.
From fourcolor Require Import hypermap geometry jordan.
From GraphTheory Require Import edone preliminaries digraph sgraph.
From GraphTheory Require Import coloring degree degeneracy ramsey.
From GraphTheory Require Import hmap_ops embedding K4plane plane_minor.

Set SsrOldRewriteGoalsOrder.  (* change Set to Unset when porting the file,
  then remove the line when requiring MathComp >= 2.6 *)
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Set Bullet Behavior "Strict Subproofs".

(** * Euler's Formula for Plane Graphs *)

(** Euler's formula for a plane embedding: [#|G| + F = #|E(G)| + 2 * C],
with [F] faces and [C] components. Hence a plane graph with at least 3
vertices has at most [3 * #|G| - 6] edges, a vertex of degree at most 5,
and is 6-colorable. *)

Section PlaneEuler.
Variables (G : sgraph) (g : plane_embedding G).

Local Notation D := (emb_map g).

Hypothesis simpleD : simple_hmap D.

(** Euler's formula: a simple plane embedding of [G] with [F] faces and [C]
components satisfies [#|G| + F = #|E(G)| + 2 * C]. *)
Lemma plane_Euler : #|G| + fcard face D = #|E(G)| + (n_comp (--) G).*2.
Proof.
have embg := emb_embedding g.
have := even_genusP D.
rewrite /even_genus (eqP (emb_planar g)) /Euler_lhs /Euler_rhs.
rewrite (card_emb embg simpleD) (emb_n_comp embg) (emb_ncard embg).
rewrite (emb_ecard embg simpleD).
move: (n_comp _ _) (#|E(G)|) (#|G|) (fcard _ _) => c m n f.
by rewrite add0n -[m.*2]addnn addnA addnC => /addnI <-; rewrite addnC.
Qed.

(** A face of arity 2 bounds an isolated edge: [face x = edge x] and [node]
fixes both [x] and [edge x]. *)
Lemma face2 (x : D) : arity x = 2 ->
  [/\ face x = edge x, node x = x & node (edge x) = edge x].
Proof.
move=> ax2; have plainD := plane_emb_plain g.
have ffx : face (face x) = x by rewrite -[RHS](iter_face_arity x) ax2.
have nfx : node (face x) = edge x by rewrite -[x in RHS]faceK plain_eq.
have nx : node x = edge (face x).
  by rewrite -[in LHS]ffx -[face x in RHS]faceK plain_eq.
have fx : face x = edge x.
  apply/eqP; apply: contraT => fxNex.
  have cn : cnode (face x) (edge x) by rewrite -nfx fconnect1.
  have /negP[] := simpleD fxNex cn.
  by rewrite -nx (plain_eq plainD) cnodeC fconnect1.
by split; [|rewrite nx fx (plain_eq plainD)|rewrite -{1}fx nfx].
Qed.

(** A dart connected to a dart [x] of a face of arity 2 is [x] or [edge x]. *)
Lemma gcomp_face2 (x z : D) : arity x = 2 -> gcomp x z -> z \in [:: x; edge x].
Proof.
move=> ax2; have [fx nx nex] := face2 ax2; have plainD := plane_emb_plain g.
have fex : face (edge x) = x by rewrite -fx -[RHS](iter_face_arity x) ax2.
have cl : closed glink (mem [:: x; edge x]).
  apply: (intro_closed (@glinkC D)) => u v.
  rewrite /glink /= !unfold_in /= !orbF.
  by move=> /or3P[]/eqP<- /pred2P[]->;
     rewrite ?fx ?nx ?nex ?fex ?(plain_eq plainD) eqxx ?orbT.
by move=> /(closed_connect cl) <-; rewrite !inE eqxx.
Qed.

Let root_glink (x : D) : roots glink (root glink x).
Proof. by rewrite roots_root //; apply: glinkC. Qed.

(** There are at most as many faces of arity 2 as connected components. *)
Lemma n_comp_face2 :
  \sum_(x in froots (@face D)) (arity x == 2) <= n_comp glink D.
Proof.
pose P := [pred x : D | (x \in froots face) && (arity x == 2)].
have -> : \sum_(x in froots (@face D)) (arity x == 2) = #|P|.
  by rewrite -sum1_card big_mkcondr.
have rinj : {in P &, injective (root (@glink D))}.
  move=> x y /andP[rx ax2] /andP[ry _] /eqP.
  rewrite root_connect; last exact: glinkC.
  move/(gcomp_face2 (eqP ax2)); rewrite !inE => /pred2P[->//|yex].
  have [fx _ _] := face2 (eqP ax2).
  have cxy : cface x y by rewrite yex -fx fconnect1.
  rewrite -(eqP rx) -(eqP ry); apply/eqP.
  by rewrite root_connect //; apply/fconnect_sym/faceI.
rewrite -(card_in_imset rinj).
apply/subset_leq_card/subsetP => _ /imsetP[x _ ->].
by rewrite inE /= root_glink.
Qed.

(** If [G] has at least 3 vertices and all faces not of arity 2 have arity
at least [a + 2], then [a * #|E(G)| + 2 * (a + 2) <= (a + 2) * #|G|]. *)
Lemma plane_card_edge_arity a : 2 < #|G| ->
  (forall x : D, arity x != 2 -> a + 2 <= arity x) ->
  a * #|E(G)| + (a + 2).*2 <= (a + 2) * #|G|.
Proof.
move=> G3 arityD.
have embg := emb_embedding g; have plainD := plane_emb_plain g.
have E := plane_Euler.
set k := \sum_(x in froots (@face D)) (arity x == 2).
have kc : k <= n_comp (--) G by rewrite -(emb_n_comp embg) n_comp_face2.
have S : (a + 2) * fcard face D <= #|E(G)|.*2 + a * k.
  have -> : fcard face D = #|froots (@face D)|.
    by apply: eq_card => z; rewrite !inE andbT.
  rewrite -(card_emb embg simpleD) (sum_roots_order faceI) big_distrr.
  rewrite -big_split mulnC -sum_nat_const; apply: leq_sum => x _ /=.
  by case: eqP => [->|/eqP/arityD]; rewrite ?muln1 ?muln0 ?addn0 // addnC.
have DG : #|G| <= #|D| by rewrite -(emb_ncard embg); apply: max_card.
have c1 : 0 < n_comp (--) G.
  have /card_gt0P[d _] : 0 < #|D| by apply: leq_trans DG; apply: ltnW (ltnW G3).
  rewrite -(emb_n_comp embg); apply/card_gt0P; exists (root glink d).
  by rewrite inE /= root_glink.
have c2 : 0 < k -> 1 < n_comp (--) G.
  pose P := [pred x in froots (@face D) | arity x == 2].
  have [x /andP[_ /eqP ax2] _|noP] := pickP P; last first.
    rewrite /k big1 // => x xr; have := noP x; rewrite /= xr.
    by case: eqP.
  have [y yN] : exists y : D, y \notin [:: x; edge x].
    apply/existsP; apply: contraTT G3; rewrite negb_exists -leqNgt.
    move=> /forallP yin; apply: leq_trans DG _.
    apply: leq_trans (card_size [:: x; edge x]).
    by apply/subset_leq_card/subsetP => y _; have := yin y; rewrite negbK.
  have rxy : root glink x != root glink y.
    rewrite root_connect; last exact: glinkC.
    by apply: contra yN; apply: gcomp_face2.
  rewrite -(emb_n_comp embg).
  apply: leq_trans (_ : 2 <= #|[set root glink x; root glink y]|) _.
    by rewrite cards2 rxy.
  apply/subset_leq_card/subsetP => r.
  by rewrite !inE => /pred2P[]->; rewrite root_glink.
move: (n_comp _ _) (#|E(G)|) (#|G|) (fcard _ _) k E S kc c1 c2.
move=> c m n f {}k E S kc c1 c2.
have key : (a + 2).*2 + a * k <= (a + 2) * c.*2.
  case: (posnP k) => [->|/c2 c_gt1].
    by rewrite muln0 addn0 -doubleMr leq_double leq_pmulr.
  apply: leq_trans (_ : (a + 2).*2 + a * c <= _).
    by rewrite leq_add2l leq_mul2l kc orbT.
  case: c c_gt1 {kc c1 c2 E} => [|[|c]] // _.
  rewrite -doubleMr -[(_ * _).*2]addnn; apply: leq_add.
    by rewrite -mul2n mulnC leq_mul2l ltnS orbT.
  by rewrite leq_mul2r leq_addr orbT.
rewrite -(leq_add2r ((a + 2) * f)) -mulnDr E mulnDr.
apply: leq_trans (leq_add (leqnn _) S) _.
by rewrite mulnDl [2 * m]mul2n -!addnA leq_add2l addnCA leq_add2l.
Qed.

(** A face of arity 3 bounds a triangle, so [G] is not triangle-free. *)
Lemma face3_triangle (x : D) : arity x = 3 -> ~~ 3.-clique_free G.
Proof.
move=> ax3; have := emb_face_cycle (emb_embedding g) x.
rewrite /orbit ax3 /= => /and4P[uv vw wu _].
by apply/triangle_freeP => /(_ _ _ _ uv vw wu).
Qed.

End PlaneEuler.

(** Euler's formula: every planar graph has a simple plane embedding with
[#|G| + F = #|E(G)| + 2 * C] for [F] faces and [C] components. *)
Corollary Euler_formula (G : sgraph) : inhabited (plane_embedding G) ->
  exists2 g : plane_embedding G, simple_hmap (emb_map g) &
    #|G| + fcard face (emb_map g) = #|E(G)| + (n_comp (--) G).*2.
Proof.
by move=> [/simple_embedding [g simpleD]]; exists g => //; apply: plane_Euler.
Qed.

(** ** Edge bounds *)

(** A simple plane graph with at least three vertices has at most
[3 * #|G| - 6] edges. *)
Theorem plane_card_edge (G : sgraph) :
  inhabited (plane_embedding G) -> 2 < #|G| -> #|E(G)| + 6 <= 3 * #|G|.
Proof.
move=> [/simple_embedding [g simpleD]] G3.
rewrite -[#|E(G)|]mul1n; apply: (plane_card_edge_arity simpleD) G3 _ => x.
by rewrite add1n ltn_neqAle eq_sym => ->; rewrite plane_emb_arity2.
Qed.

(** A triangle-free simple plane graph with at least three vertices has at
most [2 * #|G| - 4] edges. *)
Theorem plane_card_edge_triangle_free (G : sgraph) :
  inhabited (plane_embedding G) -> 2 < #|G| -> 3.-clique_free G ->
  #|E(G)| + 4 <= 2 * #|G|.
Proof.
move=> [/simple_embedding [g simpleD]] G3 tfG.
rewrite -(leq_pmul2l (_ : 0 < 2)) // mulnDr mulnA.
apply: (plane_card_edge_arity simpleD) G3 _ => x x2.
have x3 : 3 != arity x.
  by apply: contraTneq tfG => /esym/face3_triangle.
by rewrite ltn_neqAle x3 ltn_neqAle eq_sym x2 plane_emb_arity2.
Qed.

(** ** Degrees and colourings *)

(** Every simple plane graph has a vertex of degree at most 5. *)
Theorem plane_mindeg (G : sgraph) : inhabited (plane_embedding G) -> δ(G) <= 5.
Proof.
move=> gG; have [G2|G3] := leqP #|G| 2.
  exact: leq_trans (bigminn_le_id _ _ _) (leq_trans G2 _).
rewrite -ltnS -(ltn_pmul2r (leq_trans _ G3)) //.
apply: leq_ltn_trans (mindeg_card G) _.
rewrite -[6]/(2 * 3) -mulnA ltn_pmul2l //.
by apply: leq_trans (plane_card_edge gG G3); rewrite -addn1 leq_add2l.
Qed.

(** Simple plane graphs are 5-degenerate. *)
Theorem plane_degenerate (G : sgraph) :
  inhabited (plane_embedding G) -> 5.-degenerate [set: G].
Proof.
move=> gG A _ /set0Pn[a aA].
have [/exists_inP[x xA /eqP xN]|/exists_inPn isoN] :=
  boolP [exists x in A, N(x) :&: A == set0].
  by exists x; rewrite // xN cards0.
have nisoA : no_isolated (induced A).
  move=> x; have /set0Pn[y /setIP[xy yA]] := isoN _ (valP x).
  by exists (Sub y yA); rewrite induced_edge /= -in_opn.
have gA : inhabited (plane_embedding (induced A)).
  by case: gG => g; apply: subgraph_plane_embedding (induced_sub A) nisoA g.
have [x xA Ex] := mindeg_induced aA; exists x; rewrite // Ex.
exact: plane_mindeg.
Qed.

(** Six colour theorem: simple plane graphs are 6-colourable. *)
Theorem plane_chi (G : sgraph) : inhabited (plane_embedding G) -> χ(G) <= 6.
Proof.
move=> gG; rewrite -chiT.
exact: degenerate_chi (plane_degenerate gG).
Qed.

(** ** Examples *)

(** ['K_4] has a simple plane embedding with 4 faces. *)
Remark Euler_K4 :
  exists2 g : plane_embedding ('K_4), simple_hmap (emb_map g) &
    fcard face (emb_map g) = 4.
Proof.
have [g simpleD] := simple_embedding K4_plane_emb.
exists g => //; apply/eqP; rewrite -(eqn_add2l 4).
by have := plane_Euler simpleD; rewrite card_ord card_edge_Kn n_comp_Kn => ->.
Qed.

(** ['K_4] attains the bound of [plane_card_edge]. *)
Remark plane_card_edge_K4 : #|E('K_4)| + 6 = 3 * #|'K_4|.
Proof.
apply/eqP; rewrite eqn_leq plane_card_edge ?card_ord ?card_edge_Kn //.
exact: (inhabits K4_plane_emb).
Qed.

(** ['K_2,2] attains the bound of [plane_card_edge_triangle_free]. *)
Remark plane_card_edge_K22 : #|E('K_2,2)| + 4 = 2 * #|'K_2,2|.
Proof.
have cK : #|'K_2,2| = 4 by rewrite card_sum !card_ord.
apply/eqP; rewrite eqn_leq.
rewrite plane_card_edge_triangle_free ?triangle_free_Knm ?cK //.
  by rewrite card_edge_Knm.
by apply: small_planar; rewrite ?cK //; apply: no_isolated_Knm.
Qed.

(** The degree, degeneracy and colouring bounds hold for ['K_4]. *)
Remark plane_K4 : [/\ δ('K_4) <= 5, χ('K_4) <= 6 &
  5.-degenerate [set: 'K_4]].
Proof.
have gK := inhabits K4_plane_emb.
by split; [exact: plane_mindeg|exact: plane_chi|exact: plane_degenerate].
Qed.
