From Coq Require Import List ZArith Bool Lia PrimString.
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

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect.
Import Frame NativeStore Pack Select.
From Huma Require Import HumaDutBus HumaDutSlots HumaDutLoadCore HumaDutParcels.
Import Bus LoadLogic.
From Huma Require Import HumaDutWalkPorts HumaDutWalkBank0 HumaDutWalkBank1 HumaDutWalkBank2.
Import WalkPorts.
From Huma Require Import HumaDutCsrAlias HumaDutCsrPrecise HumaDutCsrExact HumaDutCsrEvent.

From Huma Require Import HumaDutReadRoute HumaDutMatchFtqLogic HumaDutPipelineWalkReverse HumaDutPipelineLoadRecords HumaDutLoadTrace
 HumaDutStoreTrace HumaDutLoadDecode HumaDutLoadAddress HumaDutLoadHistory HumaDutLoadFetch
 HumaDutSlotsBank3 HumaDutSlotsBank4 HumaDutCapture HumaDutCapture3 HumaDutLdStep HumaDutLdTrace
 HumaDutPipelineLoadPorts HumaDutPipelineLoadReport HumaDutPipelineStoreMasks HumaDutPriority
 HumaDutEdgeRetire HumaDutGprOrigin HumaDutGprOriginMatch HumaDutStqFastTypeQNoA HumaDutIrqWinner
 HumaDutPipelinePulseFinal HumaDutPipelinePulseLoad HumaDutPipelinePulseRetire HumaDutPipelineLoadWindow
 HumaDutPipelineLoadChecker HumaDutPipelineLoadPayload HumaDutGprData HumaDutChecker HumaDutWalkNextMode
 HumaDutWalkTrace HumaDutPipelineLoadBoundary HumaDutEdge.
Module PipelineLoadExact.
Import PipelineWalkReverse.
Section Trace.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env(S j)).
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:Priority.event (env j) (env(S j)) old i.
Let Act:=proj2 (EdgeRetire.active_iff _ _ _ _ L) E.

Lemma address : LoadDecode.enabled st=true ->
 (PhysicalEvent.passes st 19 <-> bitSlice (LdTrace.report old i) 38 70=LoadAddress.address st).
Proof.
 intro Y. destruct (Slots.on_trace _ _ _ _ L) as [B T]. fold i in B,T.
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 destruct (LoadDecode.decode_logic d st H Act) as (M&W&F&D&_).
 pose proof (LoadAddress.output_address d st H Act Y M W F) as Addr.
 pose proof (T _ ld_addr_checked) as R. unfold selected in R.
 rewrite (Capture.previous _ _ _ _ _ _ _ L ld_addr_ff) in R. fold old i in R. rewrite (proj1 (proj2 (LdTrace.table old i B))) in R.
 split.
 - intro P.
   pose proof (enabled d st H Act 833 86 334321 832 472 103140 832 339 103134 832 203 100077
     ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
     ltac:(vm_compute;reflexivity) (eq_trans (ReadRoute.bit_value _ _ _ _ D) Y)) as G.
   pose proof (matched d st H 832 340 103147 39 362385 103928 100095 105 89 832 204 32 _
     ltac:(vm_compute;auto) ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
     R (report st 362384 362385 P (port d st H 38 334321 362384 ltac:(vm_compute;reflexivity) G))) as X.
   exact (eq_trans X (MatchFtqBus.same _ _ _ _ _ Addr)).
 - intro X. rewrite X in R. refine (LoadTrace.activate _ _ _ _ 19 L ltac:(lia) _).
   intros e U A _. apply (StoreTrace.equal_nodes _ _ _ _ 32 (LoadAddress.address st)).
   + exact (read_at e st U 103928 32 105 89 _ ltac:(vm_compute;auto) R).
   + destruct (LoadDecode.decode_logic e st U A) as (Me&We&Fe&_).
     exact (proj2 (LoadAddress.output_address _ _ U A Y Me We Fe)).
Qed.

Lemma low_size d : observed d st -> LoadDecode.enabled st=true ->
 ev d st (low 100027 6)=value 6 (LoadDecode.size st).
Proof.
 intros H Y. destruct (LoadDecode.decode_logic d st H Act) as (_&_&_&_&T).
 rewrite (LoadDecode.on_size _ Y) in T.
 destruct T as [Range T]. unfold ev,low,node,RV.num,RV.lit in T|-*. cbn [evalExpr] in T |- *.
 rewrite T. change (value 6 (bitSlice (LoadDecode.size st mod 2^7) 0 6) = value 6 (LoadDecode.size st)).
 rewrite (Z.mod_small _ _ Range),bitSlice_alt by lia. unfold bitSlice'.
 rewrite Z.sub_0_r,Z.pow_0_r,Z.div_1_r,(Z.mod_small _ _ (LoadTrace.small_size st)). reflexivity.
Qed.
Lemma width : LoadDecode.enabled st=true ->
 (PhysicalEvent.passes st 20 <-> bitSlice (LdTrace.report old i) 0 6=LoadDecode.size st).
Proof.
 intro Y. destruct (Slots.on_trace _ _ _ _ L) as [B T]. fold i in B,T.
 pose proof (T _ ld_width_checked) as R. unfold selected in R.
 rewrite (Capture.previous _ _ _ _ _ _ _ L ld_width_ff) in R. fold old i in R. rewrite (proj1 (proj2 (proj2 (LdTrace.table old i B)))) in R.
 split.
 - intro P. destruct (Frame.at_edge _ _ _ _ L) as [d H].
   destruct (LoadDecode.decode_logic d st H Act) as (_&_&_&D&_).
   pose proof (enabled d st H Act 833 87 334320 832 473 103155 832 339 103134 832 203 100077
     ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
     ltac:(vm_compute;reflexivity) (eq_trans (ReadRoute.bit_value _ _ _ _ D) Y)) as G.
   destruct (report st 362386 362387 P (port d st H 40 334320 362386 ltac:(vm_compute;reflexivity) G)) as [_ V].
   fold st in H. rewrite (CsrAlias.driven H 286 83 103171 41 362387 ltac:(vm_compute;auto)
     ltac:(vm_compute;reflexivity)) in V.
   set (x:=bitSlice (LdTrace.report old i) 0 6) in *.
   change (DutTrace.signal st 103961 6 x) in R.
   pose proof (read_at d st H 103961 6 105 90 _ ltac:(vm_compute;auto) R) as X.
   assert (Q:row_at cells 286 83=Some (eqn 103171 (test (node 103961) (low 100027 6)))) by (vm_compute;reflexivity).
   assert (U:sfind 103171 st=one (Z.b2z (x=?LoadDecode.size st))).
   { rewrite <- (read_eq _ _ _ (proj1 (lookup _ _ H _ _ _ Q))).
     apply (compute _ _ H _ _ _ _ _ _ Q).
     pose proof (low_size d H Y) as Z.
     unfold ev,test,RV.resize,RV.cast. cbn [evalExpr]. fold (ev d st). rewrite Z.
     unfold ev,node. cbn [evalExpr]. unfold rd in X. rewrite X.
     change (ev d st (RV.resize 1 (RV.lit 1 (Z.b2z ((x mod 2^6)=?(LoadDecode.size st mod 2^6)))))=
       one (Z.b2z (x=?LoadDecode.size st))).
     rewrite (Z.mod_small _ _ (proj1 R)),(Z.mod_small _ _ (LoadTrace.small_size st)).
     destruct (x=?LoadDecode.size st);reflexivity. }
   rewrite U in V. destruct (Z.eqb_spec x (LoadDecode.size st));[assumption|discriminate V].
 - intro X. rewrite X in R. refine (LoadTrace.activate _ _ _ _ 20 L ltac:(lia) _).
   intros d H A _. exists (bits 6 (LoadDecode.size st)),(bits 6 (LoadDecode.size st)).
   split;[exact (read_at d st H 103961 6 105 90 _ ltac:(vm_compute;auto) R)|].
   split;[exact (low_size d H Y)|reflexivity].
Qed.

Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Hypothesis N0:StqFastTypeQNoA.rv32im s (S j).
Let N:StqFastTypeQNoA.rv32im s j:=fun t m T=>N0 t m (Nat.lt_trans _ _ _ T (Nat.lt_succ_diag_r j)).
Hypothesis F:word old 89879=0.
Hypothesis I:IrqWinner.admits old.
Hypothesis K:LoadHistory.loads (LoadHistory.key x)=true.

Definition fields:=
 bitSlice (LdTrace.report old i) 38 70=LoadAddress.address st /\
 bitSlice (LdTrace.report old i) 0 6=LoadHistory.bits (LoadHistory.key x).

Lemma pair : PipelineLoadReport.safe env s j ->
 (PhysicalEvent.passes st 19 /\ PhysicalEvent.passes st 20 <-> fields).
Proof.
 intros (V&A&D). pose proof (proj1 (PipelineLoadPorts.enabled _ _ _ _ L E N F I K V A D)) as Y.
 unfold fields. rewrite (address Y),(width Y).
 assert (U:LoadDecode.size st=LoadHistory.bits (LoadHistory.key x)).
 { pose proof (LoadFetch.fetch _ _ _ _ L Act) as R. fold st i in R.
   fold st in Y. unfold LoadDecode.enabled in Y. apply andb_prop in Y as [Y _]. apply andb_prop in Y as [Y _]. rewrite Y in R.
   unfold LoadDecode.size,hit. rewrite LoadHistory.canonical,R.
   pose proof (PipelineStoreMasks.raw _ _ _ _ L E N) as W. fold st i x in W. now rewrite W. }
 now rewrite U.
Qed.

Lemma required : PhysicalChecker.checked st -> fields.
Proof.
 intro C.
 pose proof (proj1 (proj1 (PipelineLoadRecords.necessary _ _ _ _ L E N0 F I K C))) as A.
 apply (proj1 (pair A)).
 assert (P:forall n,(n<71)%nat -> PhysicalEvent.passes st n).
 { intros n B. apply Forall_forall. intros p D.
   apply (proj1 (Forall_forall _ _) C p). apply in_concat.
   exists (nth n checker_ports []). split;[apply nth_In;exact B|exact D]. }
 exact (conj (P 19%nat ltac:(lia)) (P 20%nat ltac:(lia))).
Qed.

Lemma sufficient : PipelineLoadChecker.ready env s j -> WalkMode.records old st i ->
 GprData.needs s j i -> fields -> PhysicalChecker.checked st.
Proof.
 intros [S0 M] W G Q. apply PhysicalChecker.collect. intros n B.
 destruct (le_dec 69 n) as [Hi|Hi].
 { exact (GprData.on_trace _ _ _ _ n L ltac:(lia) (fun _=>G)). }
 destruct (proj2 (pair S0) Q) as [P19 P20].
 destruct (Nat.eq_dec n 19) as [->|A];[exact P19|].
 destruct (Nat.eq_dec n 20) as [->|D];[exact P20|].
 destruct (le_dec 2 n) as [Lo|Lo];[destruct (le_dec n 11) as [Mid|Mid]|].
 - exact (WalkTrace.check _ _ _ _ L
    (proj2 (PipelineLoadRecords.bridge _ _ _ _ L E N0 F I K S0) W) n ltac:(lia)).
 - exact (PipelineLoadChecker.port _ _ _ _ L E N F I K n B S0 (fun _=>M)
     ltac:(intro;lia) ltac:(intro;lia) ltac:(intro;lia)).
 - exact (PipelineLoadChecker.port _ _ _ _ L E N F I K n B S0 (fun _=>M)
     ltac:(intro;lia) ltac:(intro;lia) ltac:(intro;lia)).
Qed.

Theorem classify :
 PhysicalChecker.checked st <-> PipelineLoadChecker.ready env s j /\
 WalkMode.records old st i /\ GprData.needs s j i /\
 (PipelinePulseFinal.witness env s j -> fields).
Proof.
 split.
 - intro C. destruct (PipelineLoadRecords.necessary _ _ _ _ L E N0 F I K C) as (R&W&G).
   exact (conj R (conj W (conj G (fun _=>required C)))).
 - intros (R&W&G&Q). destruct (PipelinePulseLoad.decide _ _ _ _ L E N0 F I K) as [X|X].
   + exact (sufficient R W G (Q X)).
   + exact (PipelineLoadRecords.collect _ _ _ _ L E N0 F I K R W
     (PipelinePulseRetire.supplied_all _ _ _ _ L E N0 F I K (proj1 R) X) G).
Qed.
End Trace.
End PipelineLoadExact.
