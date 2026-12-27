From Coq Require Import List ZArith Bool Lia PrimString Permutation.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutInitial HumaDutInitialSweep HumaDutInitialBoot HumaDutInitialOrder
 HumaDutDivChecks HumaDutDivTotal HumaDutInputState HumaDutEdge HumaDutFrame.
From Huma Require Import HumaDutInitialPass HumaDutEdgeState.
From Huma Require Import HumaDutInitialLegal HumaDutInputDistinct HumaDutInput HumaDutInputDecl.
Module DutCycle.
Import DutInitial InitialSweep InitialBoot InitialPass InitialLegal.
Definition restrict xs s:=hfilter (map RV.lhs xs) s.
Definition base ins rows i r:=hupds (restrict ins i) (restrict (DutTrace.regs rows) r).
Lemma idem xs s : restrict xs (restrict xs s)=restrict xs s.
Proof.
 unfold restrict. destruct s;try reflexivity. cbn [hfilter]. f_equal.
 unfold hfilterStr. apply InitialBoot.filter_id. intros x X.
 exact (proj2 (proj1 (filter_In _ _ _) X)).
Qed.
Lemma filtered_key xs ks k :
 In k (map fst (hfilterStr ks xs)) -> In k ks.
Proof.
 intros H. apply in_map_iff in H as [[j v] [E I]].
 apply filter_In in I as [_ F]. cbn [fst] in *. subst j.
 destruct (existsb _ _) eqn:D; [|discriminate].
 apply existsb_exists in D as [j [L X]]. apply vid_eqb_eq in X. now subst j.
Qed.
Lemma regs_lookup xs ys a b k :
 HMapStrEmpty a -> HMapStrEmpty b ->
 (forall j, In j xs -> ~In j ys) -> In k ys ->
 haccessO (hupds (hfilter xs a) (hfilter ys b)) k = haccessO b k.
Proof.
 intros A B D I. rewrite <- (InputState.filtered_lookup b ys k I) at 1.
 destruct a as [| | |a],b as [| | |b];try contradiction;try reflexivity.
 all: assert (N:haccessV (hfilterStr xs a) k=None).
 all: try (destruct (haccessV _ _) eqn:E;[exfalso;assert (M:In k (map fst (hfilterStr xs a))) by (rewrite <-haccessV_In,E;discriminate);exact (D k (filtered_key _ _ _ M) I)|reflexivity]).
 - cbn [hfilter hupds haccessO]. rewrite N. reflexivity.
 - cbn [hfilter]. rewrite disjoint.
   + cbn [haccessO]. rewrite (haccessV_app (hfilterStr xs a) (hfilterStr ys b) k),N. reflexivity.
   + intros j J Q. exact (D _ (filtered_key _ _ _ J) (filtered_key _ _ _ Q)).
Qed.
Section Model.
Variables (m:@VModuleDecl Z) (ins outs rows:list RV.equation).
Hypothesis R:ready m ins outs rows.
Variables (i r:State).
Hypotheses (I:Forall (DutTrace.defined i) ins) (Reg:Forall (DutTrace.defined r) (DutTrace.regs rows)).
Let b:=base ins rows i r.
Let d:=@declsVModuleDecl SZ_sz_ops RV.ids RV.ops m.
Lemma initial_values : HMapStrEmpty b /\
 Forall (DutTrace.defined b) (ins++DutTrace.regs rows).
Proof.
 destruct R as (_ & A & B & C & _).
 pose proof (DutEdge.env_shape _ _ A I) as X.
 pose proof (DutInput.start_shape _ _ C Reg) as Y.
 assert (Disj:forall k,In k (map RV.lhs ins) -> ~In k (map RV.lhs (DutTrace.regs rows))).
 { intros k J Q. apply (input_disjoint _ _ _ A C B k J).
   apply in_map_iff in Q as [e [<- E]]. apply in_map. apply in_or_app. left.
   exact (proj1 (proj1 (filter_In _ _ _) E)). }
 split;[apply InputState.combined_shape;now apply InputState.filtered_shape|].
 apply Forall_forall. intros e E. apply in_app_iff in E as [L|L].
 - apply (transport _ _ _ (proj1 (Forall_forall _ _) I e L)).
   unfold b,base,restrict. cbn [hfind hmove].
   rewrite InputState.outside_key;[now rewrite (InputState.filtered_lookup _ _ _ (in_map RV.lhs _ _ L))|now apply InputState.filtered_shape|exact Y|].
   exact (Disj _ (in_map RV.lhs _ _ L)).
 - apply (transport _ _ _ (proj1 (Forall_forall _ _) Reg e L)).
   unfold b,base,restrict. cbn [hfind hmove]. rewrite (regs_lookup _ _ _ _ _ X Y Disj (in_map RV.lhs _ _ L)).
   reflexivity.
Qed.
Lemma values t : Unique.insert (ins++DutTrace.regs rows) Unique.Leaf=Some t ->
 available d b t.
Proof.
 intros E k P.
 destruct (inserted _ _ _ E _ P) as [Q|Q].
 2:{ exfalso. assert (X:forall j,Unique.mem j Unique.Leaf=false) by (intro j;induction j;cbn;auto).
     rewrite X in Q. discriminate. }
 apply in_map_iff in Q as [e [<- J]].
 pose proof (proj1 (Forall_forall _ _) (proj2 initial_values) e J) as V.
 assert (Dec:NS.declared d (RV.lhs e)).
 { destruct R as (M & A & B & C & _). unfold generated_module,packed_circuit in M.
   rewrite A,B in M. apply in_app_iff in J as [L|L].
   - exact (InputDecl.declared _ _ _ _ _ _ M C _ (in_map RV.lhs _ _ L)).
   - apply (circuit_domain _ _ _ _ _ _ M C e). left.
     exact (proj1 (proj1 (filter_In _ _ _) L)). }
 rewrite Frame.read_eq by exact Dec. unfold DutTrace.defined in V.
 destruct (RV.address e);[destruct V as [v [H _]]|destruct V as [v [_ H]]];eexists;exact H.
Qed.
Theorem settle :
 let dst:=update m rows outs b in
 update m rows outs dst=dst /\ Forall (DutTrace.defined dst) (rows++outs).
Proof.
 intro dst. pose proof R as (_ & A & O & C & _).
 destruct (audit _ _ _ A O C) as [Out (t & u & Init & Checked)].
 assert (P:Permutation (rows++outs) (rows++rotate outs)).
 { apply Permutation_app_head. destruct outs;[reflexivity|apply Permutation_cons_append]. }
 pose proof (Permutation_NoDup (Permutation_map RV.lhs P) (dut_unique _ _ C O)) as N.
 pose proof (Permutation_Forall P (built _ _ _ _ R)) as T.
 destruct initial_values as [F V].
 destruct (pass _ _ _ _ _ Checked N T F (values _ Init)) as [Fix Def].
 split;[exact Fix|].
 apply Forall_forall. intros e E. pose proof (Permutation_in _ P E) as J.
 destruct (RV.clocked e) eqn:Clk;[|exact (proj1 (Forall_forall _ _) Def _ J Clk)].
 assert (Y:In e (DutTrace.regs rows)).
 { apply filter_In. split;[|exact Clk]. apply in_app_iff in E as [L|L];[exact L|].
   pose proof (proj1 (Forall_forall _ _) Out _ L). congruence. }
 refine (transport b _ _ _ (EdgeState.frame_register _ _ _ _ N J Clk F)).
 exact (proj1 (Forall_forall _ _) V _ (in_or_app _ _ _ (or_intror Y))).
Qed.
End Model.
Definition step m s:=match DutTrace.evaluate m s with Sret t=>t | Fail _=>s end.
Definition sample m ins i r := step m (step m (hupds (restrict ins i) r,HMapEmpty)).
Theorem cycle m ins outs rows i r : ready m ins outs rows ->
 Forall (DutTrace.defined i) ins -> Forall (DutTrace.defined r) (DutTrace.regs rows) ->
 restrict (DutTrace.regs rows) r=r ->
 DutTrace.cycle m ins outs rows i r (sample m ins i r).
Proof.
 intros R I Reg F.
 pose proof (settle _ _ _ _ R i r I Reg) as [Fix Def].
 unfold base in Fix,Def. rewrite F in Fix,Def.
 pose (a:=(hupds (restrict ins i) r,HMapEmpty):IFF).
 destruct (round _ _ _ _ a R) as (s & E & U).
 destruct (round _ _ _ _ s R) as (t & H & V).
 assert (Q:sample m ins i r=t).
 { change (step m (step m a)=t). unfold step. now rewrite E,H. }
 rewrite Q. rewrite U in V. unfold a at 1 in V. cbn [fst] in V.
 rewrite Fix in V. split.
 - split.
   + exact (chain_step (chain_step (chain_bottom a (DutTrace.evaluate m)) E) H).
   + change (DutTrace.evaluate m (fst t,HMapEmpty)=Sret t).
     rewrite V. change (DutTrace.evaluate m (update m rows outs (fst a),HMapEmpty)=Sret t).
     rewrite <-U. exact H.
 - rewrite V. now apply Forall_app.
Qed.
End DutCycle.
