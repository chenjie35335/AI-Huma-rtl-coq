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
From Huma Require Import HumaDutFrame HumaDutStore HumaDutBus HumaDutSlots
  HumaDutSlotsBank0 HumaDutPack HumaDutSelect HumaDutCapture HumaDutCapture0
  HumaDutPc HumaDutDest.
Import Frame NativeStore Bus Capture PhysicalPc.
From Huma Require Import HumaDutNpc HumaDutPriority HumaDutEdge HumaDutEdgeRetire.
Import Npc.
From Huma Require Import HumaDutCsrEvent HumaDutLoadCore.
From Huma Require Import HumaDutNpcFault HumaDutNpcEvent.
Import LoadLogic.
From Huma Require Import HumaDutLoadFetch HumaDutLoadDecode HumaDutLoadHistory
  HumaDutLdClass HumaDutNpcFetch HumaDutReadRoute.
From Huma Require Import HumaDutSeqDecode HumaDutFetchLine.

From Huma Require Import HumaDutSeqFetch HumaDutPclenShared HumaDutMatchSource
 HumaDutMatchFtqRead HumaDutMatchFtqOrigin HumaDutMatchFront HumaDutStq
 HumaDutNpcTrace HumaDutGprOrigin HumaDutGprOriginCert HumaDutGprCommit
 HumaDutGprSplit HumaDutGprTrace HumaDutNoWriteTrace HumaDutNoWrite HumaDutWb
 HumaDutGprAddr HumaDutGprData HumaDutRobFlags HumaDutRetire HumaDutCsrIrq
 HumaDutRobMask HumaDutReadTrace HumaDutStqProtocol HumaDutChecker HumaDutMatchReplay.

From Huma Require Import HumaDutSequential HumaDutStqFastOrigin HumaDutStqStaOrigin
 HumaDutStqStaWitness HumaDutStqFastCombined HumaDutStqDataVersion HumaDutStqTrace
 HumaDutSqNextReplay HumaDutSqNextPermit HumaDutSqNextGeneration HumaDutMatchRobPath
 HumaDutSqNormal HumaDutMemStep HumaDutUpstream HumaDutStoreBus HumaDutStoreTrace
 HumaDutLdStep HumaDutLdEnable HumaDutLdRefine HumaDutLoadTrace HumaDutSlotsBank2
 HumaDutCapture3 HumaDutSlotsBank3 HumaDutCapture2 HumaDutCapture1 HumaDutSlotsBank1 HumaDutNoWrite HumaDutCommit HumaDutStqFastCode HumaDutStqFastSingle HumaDutStqFastPayload HumaDutStqFastOutputs HumaDutStqFastChecker HumaDutStoreLanes
 HumaDutDestTrace HumaDutStoreDecode HumaDutStoreDecodeData HumaDutLoadAddress HumaStore HumaDutGprNoRd.
From Huma Require Import HumaDutStqFastTypeAlu HumaDutNormalBank HumaDutCsrRoute HumaDutCsrNormalMasks
 HumaDutGprPositiveLookup HumaDutGprOriginCommit HumaDutStqFastTypeNormal
 HumaDutGprOriginMatch HumaDutRefinement HumaDutGprArithmetic HumaDutResultRd
 HumaDutUValue HumaDutExLoadReplay.
From Huma Require Import HumaDutPipelineFencePermit HumaDutFenceNextSlot HumaDutStqFastTypeStore
 HumaDutPipelineWidth HumaDutStqFastTypeQNoA HumaDutFrontRetired HumaDutSharedIssue.
From Huma Require Import HumaDutGprOriginCert HumaDutFenceNextFetch HumaDutFenceNextDenied HumaDutPipelineFenceDecode.
Module PipelineSystemGpr.
Lemma excluded x:LoadHistory.key x=115 -> GprSplit.candidate x=false.
Proof.
 intro K. apply GprSplit.system.
 - rewrite <-PipelineFenceDecode.low,K. reflexivity.
 - unfold LoadHistory.key,LoadHistory.funct3,LoadHistory.opcode in K.
   assert (F:0<=bitSlice x 12 15<8).
   { rewrite bitSlice_alt by lia. unfold bitSlice'. apply Z.mod_pos_bound. lia. }
   assert (D:0<=bitSlice x 0 7<128).
   { rewrite bitSlice_alt by lia. unfold bitSlice'. apply Z.mod_pos_bound. lia. }
   apply (f_equal (fun z=>Z.shiftr z 12)) in K. cbn beta in K.
   rewrite Z.shiftr_lor,Z.shiftr_shiftl_l in K by lia.
   replace (Z.shiftr (bitSlice x 0 7) 12) with 0 in K by (symmetry;rewrite Z.shiftr_div_pow2 by lia;apply Z.div_small;exact D || lia).
   rewrite Z.lor_0_r,Z.sub_diag,Z.shiftl_0_r in K. exact K.
Qed.
Section Trace.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let st:=fst(s(S j)).
Let old:=fst(s j).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:Priority.event (env j) (env (S j)) old i.
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Hypothesis Key:LoadHistory.key x=115.
Hypothesis Off:GprOrigin.get (GprOrigin.source s j i) GprOriginCert.Permit=0.
Lemma registers n:(67<=n<=70)%nat -> PhysicalEvent.passes st n.
Proof.
 intro B. pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as I.
 assert (F:GprSplit.candidate (FetchLine.instruction old i)=false).
 { apply excluded. unfold old.
   rewrite (Sequential.instruction _ _ _ _ i (DutEdge.previous _ _ _ _ L) I). unfold i. rewrite
     <- (proj2 (PipelineWidth.instruction _ _ _ _ L N E)). exact Key. }
 destruct (Nat.eq_dec n 67) as [->|D].
 - refine (GprAddr.on_trace _ _ _ _ L 67%nat ltac:(lia) _). intro V.
   change (WB.writes (RobMask.writes old i) (Dest.dest old i mod 32)=negb (GprAddr.rd st (FetchLine.instruction old i)=?0)). rewrite (GprSplit.zero st _ (or_introl F)).
   change (WB.writes (RobMask.writes old i) (Dest.dest old i mod 32)=false).
   assert (W:RobMask.writes old i=false).
   { apply (Sequential.suppressed _ _ _ _ _ L I E).
     fold i. rewrite Off. discriminate. }
   now rewrite W.
 - exact (GprSplit.no_write _ _ _ _ n L ltac:(lia) (fun _ _=>or_introl F)).
Qed.
End Trace.
End PipelineSystemGpr.
