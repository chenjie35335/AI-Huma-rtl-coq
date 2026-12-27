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

From Huma Require Import HumaDutSequential HumaDutGprPermit HumaDutGprOriginLink HumaDutGprOriginMatch.


From Huma Require Import HumaDutGrant HumaDutBankRead HumaDutCsrRead HumaDutLdEnable
 HumaDutModeNext HumaDutModeNextFlush HumaDutModeStep HumaDutTrapAgreement HumaDutTrapCases HumaDutCsrTrace HumaDutCsrRoute HumaDutCsrSlots0 HumaDutCsr HumaDutModePolicy HumaDutCsrNormalMasks HumaDutCsrNormalFinal HumaDutCsrNormalInject HumaDutModeEvent HumaDutCsrAlias HumaDutBankRef HumaDutCsrReadonly HumaDutCsrSlots1 HumaDutCsrCommands HumaDutTransactions HumaDutCsrNormalMisaLink HumaDutCsrNormalPins HumaDutCsrSlots2 HumaDutCsrSlots3 HumaDutCsrSlots4 HumaDutStoreRetirement HumaDutFenceNextEntry HumaDutFenceNextDenied HumaDutFence.
From Huma Require Import HumaDutParcels HumaDutWalkPorts HumaDutRefinement
 HumaDutPtwNextRefRecords HumaDutPtwNextIwalk HumaDutPtwNextLookupRecords HumaDutPtwNextItlb
 HumaDutPtwNextRetire HumaDutWalkNextIqRoute HumaDutWalkNextIqOrigin HumaDutWalkNextMode
 HumaDutWalkNextBareReply HumaDutPtwNextRecords.
From Huma Require Import HumaDutNormalBank HumaDutTrapNextSeip HumaDutCsrNormalAlias
 HumaDutSeip HumaDutCsrPrecise HumaDutCsrWrite HumaDutIrqCapture HumaDutIrqBits.
From Huma Require Import HumaDutCsrPathTerminal HumaDutCsrPathOrdinary HumaDutCsrPathCommand HumaDutRobDoneSpan
 HumaDutTrapNextEpc HumaDutTrapNextVector HumaDutTrapNextIrq HumaDutTrapNextAdmits.
From Huma Require Import HumaDutPipelineSeipOrigin HumaDutCsrPathExact HumaDutCsrPathCommit HumaDutKnownMismatch HumaDutCsrNormalHistory.

From Huma Require Import HumaDutPipelineSeipPassive HumaDutPipelineSeipContinuous
 HumaDutPipelineSeipFailure HumaDutCsrPathRequest HumaDutCsrPathRoute HumaDutCsrPathHead
 HumaDutCsrPathClassHistory HumaDutCsrPathField HumaDutStqFastTypeQNoA HumaDutFrontRetired
 HumaDutPipelineWidth.
From Huma Require Import HumaDutPipelineSeipRoute HumaDutCsrPathProgress
 HumaDutCsrPathAllocation HumaDutCsrPathSerialLive HumaDutCsrPathLink HumaDutCsrPathWindow 
 HumaDutCsrNormalImmediate HumaDutCsrNormalIssue HumaDutCsrNormalSlotHistory HumaDutCsrNormalBuffer.
From Huma Require Import HumaDutPipelineSeipPacket HumaDutPipelineSeipOff HumaDutPipelineSeipAddress
 HumaDutMatchDecodeBus HumaDutRobDoneCapacity HumaDutWbRobRetained HumaDutWbRobNonzero HumaDutNpcRob
 HumaDutGprIqDispatch HumaDutCsrPathRowIssue HumaDutCsrPathField HumaDutCsrPathClassHistory.
From Huma Require Import HumaDutCsrPathWrite HumaDutCsrPathBits HumaDutCsrPathReads HumaDutCsrNormalPort HumaDutCsrNormalReadDut HumaDutStatusBits HumaDutCsrPathZicsr HumaDutCsrNormalImmediate HumaDutCsrNormalAlias.

From Huma Require Import HumaCsrChecker.
Module PipelineSeipReplay.
Import CsrPathWrite CsrNormalBuffer CsrNormalPort.
Definition apply ex n b :=
 let source:=Z.testbit (src ex) n in
 if op ex =? 2 then source || b else if op ex =? 3 then negb source && b else source.
Definition affects s j n:=
 CsrPathCommand.accepts s j 0x344 ||
 (CsrPathCommand.accepts s j 0x144 && (n=?1) && Z.testbit (word (fst(s j)) 235491) 1).
Definition software s j n :=
 let b:=Z.testbit (word (fst(s j)) 235487) n in
 if affects s j n then apply (CsrNormalHistory.packet s j) n b else b.
Lemma merge old ex n:payload ex old -> 0<=n<32 ->
 Z.testbit (result old) n=apply ex n (Z.testbit (read_csr old) n).
Proof.
 intros [C [S0 _]] N. unfold result,apply. rewrite C,S0.
 destruct (op ex=?2);[apply Z.lor_spec|]. destruct (op ex=?3);[|reflexivity].
 rewrite Z.land_spec,inv_bit by lia. reflexivity.
Qed.
Lemma pre d old n: observed d old ->
 (machine old=true \/ (supervisor old=true /\ n=1 /\ Z.testbit (word old 235491) 1=true)) ->
 Z.testbit (read_csr old) n=Z.testbit (word old 235487) n.
Proof.
 intros H [W|[W [-> D]]].
 - unfold machine,CsrReadonly.write in W. apply andb_true_iff in W as [_ W]. apply Z.eqb_eq in W.
   rewrite (CsrNormalReadDut.bus _ _ H),W. cbn [Z.eqb]. now rewrite !Z.lor_0_l,!Z.lor_0_r.
 - rewrite (CsrPathReads.supervisor_dut _ _ H W),!Z.land_spec,D. cbn [Z.testbit].
   now rewrite !andb_true_r.
Qed.
Lemma mask_bit old n x: n=1 \/ n=5 \/ n=9 ->
 Z.testbit (pending old x) n =
 if machine old || (supervisor old && (n=?1) && Z.testbit (word old 235491) 1)
 then Z.testbit (result old) n else Z.testbit x n.
Proof.
 intro R. unfold pending. destruct (machine old),(supervisor old);
 cbn [orb andb];try rewrite put_bit by lia;
 unfold mask,deleg;destruct (Z.testbit (word old 235491) 1),R as [->|[->| ->]];reflexivity.
Qed.
Section Trace.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let i:=Slots.slot (env (S j)).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:Priority.event (env j) (env (S j)) old i.
Theorem value n : n=1 \/ n=5 \/ n=9 ->
 Z.testbit (pending old (word old 235487)) n = software s j n.
Proof.
 intro N. pose proof (DutEdge.previous _ _ _ _ L) as P.
 pose proof (CsrPathCommit.positive _ _ _ _ L E) as J.
 rewrite mask_bit by exact N. unfold software,affects.
 rewrite <-!(CsrPathCommand.address _ _ _ _ _ P J). fold old. fold (machine old) (supervisor old).
 destruct (machine old || (supervisor old && (n=?1) && Z.testbit (word old 235491) 1)) eqn:G;[|reflexivity].
 rewrite orb_true_iff,!andb_true_iff,Z.eqb_eq in G.
 destruct (Frame.at_edge _ _ _ _ P) as [d H].
 assert (V:valid old=true).
 { assert (W:flag old 57254=true).
   { unfold machine,supervisor,CsrReadonly.write in G. rewrite !andb_true_iff in G. tauto. }
   rewrite (BankRead.grant_value d old H) in W. exact (proj2 (andb_prop _ _ W)). }
 pose proof (proj2 (proj2 (CsrNormalHistory.past _ _ _ _ P J V))) as A.
 rewrite (merge old _ n A ltac:(lia)),(pre d old n H). reflexivity. tauto.
Qed.
End Trace.
End PipelineSeipReplay.
