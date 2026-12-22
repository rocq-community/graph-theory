From mathcomp Require Import all_boot.
From fourcolor Require Import hypermap geometry.
From GraphTheory Require Import edone preliminaries digraph sgraph.
From GraphTheory Require Import minor smerge.
From GraphTheory Require Import hmap_ops embedding wagner.

Set SsrOldRewriteGoalsOrder.  (* change Set to Unset when porting the file,
  then remove the line when requiring MathComp >= 2.6 *)
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Set Bullet Behavior "Strict Subproofs".

(** * Minors of Plane Graphs and the Converse of Wagner's Theorem *)

(** Graphs with a plane embedding are closed under minors (without
isolated vertices). With [K5nonplanar] and [K33nonplanar], this gives
the converse of Wagner's theorem. *)

(** ** Contracting an edge of an embedded graph *)

Section ContractEdge.
Variables (G : sgraph) (D : hypermap) (g : D -> G) (x y : G).
Hypotheses (emb_g : embedding g) (simpleD : simple_hmap D) (xy : x -- y).
Hypothesis no_isoG' : no_isolated (smerge2 G x y).

(** [d] is the unique dart from [x] to [y] *)
Variables (d : D) (gd : g d = x) (ged : g (edge d) = y).

Let xDy : x != y. Proof. by rewrite (sg_edgeNeq xy). Qed.
Let G' := smerge2 G x y.
Local Notation h := (smerge2_proj xDy).
Let plainD : plain D. Proof. exact: emb_plain emb_g. Qed.

(** The node cycles of [x] and [y] are merged along the face of [edge d] *)
Let M := merge D (edge d) (finv node d).

Let plainM : plain M. Proof. exact: plainD. Qed.

Let g_finv : g (finv node d) = x.
Proof.
by apply/eqP; rewrite -gd -(emb_vertex emb_g) cnode1 (f_finv nodeI) connect0.
Qed.

Let n_ed_fd : ~~ cnode (edge d) (finv node d).
Proof. by rewrite (emb_vertex emb_g) ged g_finv eq_sym. Qed.

Let genusM : genus M = genus D.
Proof.
apply: genus_mergeX; rewrite (negbTE n_ed_fd) /=.
by apply: connect1; rewrite /= plain_face // plain_eq.
Qed.

Let cnodeM (u v : M) : cnode u v = (h (g u) == h (g v)).
Proof.
rewrite cnode_merge // !(emb_vertex emb_g) ged g_finv smerge2_proj_eq !inE.
move: (g u) (g v) => p q.
case: (eqVneq p x) => [->|pDx]; case: (eqVneq q x) => [->|qDx].
all: rewrite /= ?andbT ?andbF ?orbF //.
by rewrite orb_idr // => /andP[/eqP-> /eqP->].
Qed.

Let dartxy z : g z = x -> g (edge z) = y -> z = d.
Proof.
move=> gz gez; apply/eqP; apply: contraT => zDd.
have := simpleD zDd.
by rewrite !(emb_vertex emb_g) gz gd gez ged !eqxx => /(_ isT).
Qed.

Let proj_dart z : h (g z) != h (g (edge z)) -> z != d /\ z != edge d.
Proof.
have hxy : h x = h y by apply/eqP; rewrite smerge2_proj_eq !inE !eqxx orbT.
move=> hzN; split; apply: contraNneq hzN => ->.
  by rewrite gd ged hxy.
by rewrite (plain_eq plainD) gd ged hxy.
Qed.

Let dart_proj z : z != d -> z != edge d -> h (g z) != h (g (edge z)).
Proof.
move=> zDd zDed; rewrite smerge2_proj_eq.
have gzez : g z -- g (edge z) by rewrite -(emb_edge emb_g) adjn_edge.
rewrite (sg_edgeNeq gzez) /= !inE.
apply/negP => /andP[] /orP[] /eqP gz /orP[] /eqP gez.
- by move: gzez; rewrite gz gez sgP.
- by move: zDd; rewrite (dartxy gz gez) eqxx.
- have edz : edge z = d by apply: dartxy; rewrite ?(plain_eq plainD).
  by move: zDed; rewrite -edz (plain_eq plainD) eqxx.
- by move: gzez; rewrite gz gez sgP.
Qed.

(** The loop [d] of [M] is then deleted *)
Let D' := hdel_edge plainM d.

Let contract_emb (u : D') : G' := h (g (val (val u))).

Let cnode_contract (u v : D') : cnode u v = (contract_emb u == contract_emb v).
Proof. by rewrite cnode_hdel_edge cnodeM. Qed.

(** Every edge of [G'] is the image of a dart of [D'] *)
Let contract_edge (u v : G') : u -- v ->
  exists z : D', contract_emb z = u /\ contract_emb (edge z) = v.
Proof.
move=> uv; have [p [q [hp hq pq]]] := smerge2_proj_edge xDy uv.
have [z [gz gez]] := emb_dart emb_g pq.
have [zDd zDed] : z != d /\ z != edge d.
  by apply: proj_dart; rewrite gz gez hp hq (sg_edgeNeq uv).
exists (hdel_edge_dart plainM zDd zDed).
by rewrite /contract_emb hdel_edgeE /= gz gez.
Qed.

Let contract_emb_embedding : embedding contract_emb.
Proof.
split; first exact: plain_hdel_edge.
- by move=> w; have [w' /contract_edge[z [<- _]]] := no_isoG' w; apply: codom_f.
- exact: cnode_contract.
- move=> u v; apply/exists_inP/idP => [[z]|/contract_edge[z [zu zv]]].
    rewrite !inE !cnode_contract => /eqP-> /eqP->.
    rewrite /contract_emb hdel_edgeE; apply: smerge2_proj_hom.
      by rewrite -(emb_edge emb_g) adjn_edge.
    by case: (hdel_edge_val z) => zDd zDed; apply: dart_proj.
  by exists z; rewrite inE cnode_contract ?zu ?zv.
Qed.

(** In a simple hypermap, contracting the edge [x -- y] keeps an embedding,
with no larger genus. *)
Lemma contract_embedding_simple :
  exists (D' : hypermap) (g' : D' -> G'), embedding g' /\ genus D' <= genus D.
Proof.
exists D', contract_emb; split; first exact: contract_emb_embedding.
by rewrite -genusM; apply: genus_hdel_edge.
Qed.

End ContractEdge.

(** Contracting an edge [x -- y] keeps an embedding, with no larger genus,
if the merged graph has no isolated vertex. *)
Lemma contract_embedding (G : sgraph) (D : hypermap) (g : D -> G) (x y : G) :
  embedding g -> x -- y -> no_isolated (smerge2 G x y) ->
  exists (D' : hypermap) (g' : D' -> smerge2 G x y),
    embedding g' /\ genus D' <= genus D.
Proof.
move=> emb_g xy no_isoG'.
have [D1 [g1 [simpleD1 emb_g1 leD1]]] := remove_parallel emb_g.
have [d [gd ged]] := emb_dart emb_g1 xy.
have [D2 [g2 [emb_g2 leD2]]] := contract_embedding_simple emb_g1 simpleD1 xy
  no_isoG' gd ged.
by exists D2, g2; split; last exact: leq_trans leD1.
Qed.

(** ** Minors *)

(** In a graph without isolated vertices, merging distinct [x] and
[y] leaves no isolated vertex if some other [z] is adjacent to one of them. *)
Lemma no_isolated_smerge2 (G : sgraph) (x y z : G) :
  no_isolated G -> x != y -> z \notin [set x; y] -> (x -- z) || (y -- z) ->
  no_isolated (smerge2 G x y).
Proof.
move=> no_isoG xDy; rewrite !inE negb_or => /andP[zDx zDy] xyz w.
have [wx|wDx] := eqVneq (val w) x.
  by exists (Sub z zDy); rewrite /edge_rel/= wx eqxx zDx /= ![z -- _]sg_sym.
have [z' wz'] := no_isoG (val w).
case: (eqVneq z' y) wz' => [->|z'Dy] wz'.
  by exists (Sub x xDy); rewrite /edge_rel/= (negbTE wDx) eqxx /= wz' orbT.
by exists (Sub z' z'Dy); apply: smerge2_edge.
Qed.

(** A minor without isolated vertices keeps an embedding, with no larger
genus. *)
Lemma minor_embedding (G H : sgraph) (D : hypermap) (g : D -> G) :
  embedding g -> minor G H -> no_isolated H ->
  exists (D' : hypermap) (h : D' -> H), embedding h /\ genus D' <= genus D.
Proof.
elim/card_ind: G D g => G IH D g emb_g [phi mphi] no_isoH.
have [surj_phi conn_phi edge_phi] := mphi.
pose b := [exists x, exists y, [&& x -- y, phi x == phi y & phi x != None]].
have [/existsP[x /existsP[y /and3P[xy /eqP pxy pxN]]]|bN] := boolP b.
  have xDy : x != y by rewrite (sg_edgeNeq xy).
  have [i pxi] : exists i, phi x = Some i.
    by case: (phi x) pxN => // i; exists i.
  have [z zNxy xyz] : exists2 z, z \notin [set x; y] & (x -- z) || (y -- z).
    apply/exists_inP; apply: contraT; rewrite negb_exists_in => /forall_inP Nz.
    have clS : closed (--) (mem [set x; y]).
      apply: intro_closed => [|u v uv]; first exact: sconnect_sym.
      move=> uS; apply: contraT => /Nz.
      by case/set2P: uS => <-; rewrite uv ?orbT.
    have [j ij] := no_isoH i.
    have [x0 [y0 [x0i y0j x0y0]]] := edge_phi i j ij.
    have xi : x \in phi @^-1 Some i by rewrite !inE pxi.
    have xx0 := sub_restrict_connect (conn_phi i _ _ xi x0i).
    have x0S : x0 \in [set x; y] by rewrite -(closed_connect clS xx0) !inE eqxx.
    have y0S : y0 \in [set x; y] by rewrite -(clS _ _ x0y0).
    move: y0j; rewrite !inE; case/set2P: y0S => ->; rewrite -?pxy pxi;
      by move/eqP=> [ji]; move: ij; rewrite ji sgP.
  have no_iso' := no_isolated_smerge2 (emb_no_isolated emb_g) xDy zNxy xyz.
  have [D1 [g1 [emb_g1 le1]]] := contract_embedding emb_g xy no_iso'.
  have ltG : #|smerge2 G x y| < #|G| by rewrite -(card_smerge2 x y).
  have mphi' := minor_map_smerge2 xDy mphi pxy.
  have [D2 [h [emb_h le2]]] := IH _ ltG _ _ emb_g1 (ex_intro _ _ mphi') no_isoH.
  by exists D2, h; split; last exact: leq_trans le1.
have single i u v : phi u = Some i -> phi v = Some i -> u = v.
  move=> pu pv; apply/eqP; apply: contraT => uDv.
  have [ui vi] : u \in phi @^-1 Some i /\ v \in phi @^-1 Some i.
    by rewrite !inE pu pv.
  case/connectP: (conn_phi i _ _ ui vi) => [[|w p] /= pth vE].
    by rewrite vE eqxx in uDv.
  case/andP: pth => /andP[/andP[_ wi] uw] _; move: wi; rewrite inE => /eqP pw.
  case/existsP: bN; exists u; apply/existsP; exists w.
  by rewrite uw pu pw eqxx.
have /fin_all_exists [s sP] := surj_phi.
have subHG : subgraph H G.
  exists s => [i j sij|i j ij _]; first by apply: Some_inj; rewrite -!sP sij.
  have [u [v [ui vj uv]]] := edge_phi i j ij.
  move: ui vj; rewrite !inE => /eqP ui /eqP vj.
  by rewrite -(single _ _ _ ui (sP i)) -(single _ _ _ vj (sP j)).
exact: subgraph_embedding subHG no_isoH emb_g.
Qed.

(** ** Plane embeddings *)

(** Contracting an edge of a plane graph gives a plane graph, if the merged
graph has no isolated vertex. *)
Lemma contract_plane_embedding (G : sgraph) (x y : G) :
  x -- y -> no_isolated (smerge2 G x y) ->
  plane_embedding G -> inhabited (plane_embedding (smerge2 G x y)).
Proof.
move=> xy no_isoG' [D g emb_g planarD].
have [D' [g' [emb_g' leD']]] := contract_embedding emb_g xy no_isoG'.
by exists; apply: Build_plane_embedding emb_g' (le_genus_planar leD' planarD).
Qed.

(** A minor without isolated vertices of a plane graph is a plane graph. *)
Lemma minor_plane_embedding (G H : sgraph) :
  minor G H -> no_isolated H ->
  plane_embedding G -> inhabited (plane_embedding H).
Proof.
move=> mGH no_isoH [D g emb_g planarD].
have [D' [h [emb_h leD']]] := minor_embedding emb_g mGH no_isoH.
by exists; apply: Build_plane_embedding emb_h (le_genus_planar leD' planarD).
Qed.

(** ** The converse of Wagner's theorem *)

(** Converse of Wagner's theorem: a plane graph has neither a ['K_3,3]
nor a ['K_5] minor. *)
Theorem Wagner_converse (G : sgraph) :
  inhabited (plane_embedding G) -> ~ minor G 'K_3,3 /\ ~ minor G 'K_5.
Proof.
case=> g; split => mGK; [apply: K33nonplanar|apply: K5nonplanar].
  exact: minor_plane_embedding mGK (@no_isolated_Knm 2 2) g.
exact: minor_plane_embedding mGK (@no_isolated_Kn 3) g.
Qed.

(** A graph without isolated vertices has a plane embedding if and only
if it has neither a ['K_3,3] nor a ['K_5] minor. *)
Theorem Wagner_iff (G : sgraph) : no_isolated G ->
  inhabited (plane_embedding G) <-> ~ minor G 'K_3,3 /\ ~ minor G 'K_5.
Proof. by move=> no_isoG; split; [apply: Wagner_converse|apply: Wagner]. Qed.
