From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus HumaDutSlots HumaDutEdge.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutCsrPathGroupDone HumaDutCsrPathReadValue HumaDutCsrPathResult
 HumaDutCsrPathPacket HumaDutStatusBits HumaDutGprPacket HumaDutResultPath.
From Huma Require Import HumaDutCsrPathGprRoute HumaDutCsrPathRequest HumaDutCsrPathProgress
 HumaDutCsrPathCompletion HumaDutCsrPathSerialLive HumaDutCsrPathClassHistory HumaDutWbRobRetained
 HumaDutWbRobExclusive HumaDutWbRobGeneration HumaDutWbRobOwned HumaDutWbRobTransition HumaDutWbRob
 HumaDutWbRobNonzero HumaDutWbRobOrdinary HumaDutLdEnable HumaDutPriority HumaDutRobDonePhysical
 HumaDutPrf HumaDutGprOrigin HumaDutGprOriginMatch HumaDutGprOriginCommit HumaDutRobFlags
 HumaDutCsrIrq HumaDutGprAddr HumaDutUValue HumaDutRdLookup HumaDutRdPlan HumaDutLoadHistory
 HumaDutResultRd HumaDutLoadDecode HumaDutChecker HumaDutCsrNormalImmediate HumaDutStoreRetirement
 HumaDutLoadFetch HumaDutCsrPathField HumaDutCsrPathDenied.
From Huma Require Import HumaDutCsrPathMarkAddress.

From Huma Require Import HumaDutCsrPathReadFamily HumaDutCsrPathCommit.
From Huma Require Import HumaDutCsrPathAllow HumaDutCsrPathDstIssue HumaDutSqNextReplay
 HumaDutStqFastTypeLink.
From Huma Require Import HumaDutCsrPathFreeRetire.
From Huma Require Import HumaDutCsrPathSnapInvariant.
From Huma Require Import HumaDutCsrPathRefReach HumaDutCsrPathSnapRepair HumaDutStqFastTypeQPlain.
From Huma Require Import HumaDutCsrPathPendingControl HumaDutNpcDeepTagUnited HumaDutRobDoneHistory.
From Huma Require Import HumaDutFrontRetired.
From Huma Require Import HumaDutCsrPathIqLimitReach.
From Huma Require Import HumaDutCsrPathIqOncePool HumaDutCsrPathIqPtrFinish.
From Huma Require Import HumaDutCsrPathIqPairControl.
From Huma Require Import HumaDutCsrPathGpr HumaDutPipelineResult HumaDutPipelineProductReplay
 HumaDutPipelineSeipOwner HumaDutStqFastTypeQNoA HumaDutReadZero HumaDutArbExec HumaDutArbReplay.
From Huma Require Import HumaDutPipelineZicsrIssue HumaDutPipelineZicsrProducer HumaDutCsrPathAliasRead.
From Huma Require Import HumaDutGprLast HumaDutWbRobRetained HumaDutArbResults HumaDutReadZero HumaDutArbIssue
 HumaDutArbExec HumaDutArbInteger HumaDutWbRobExclusive HumaDutGprLastAlu HumaDutBus HumaDutArbReplay HumaDutCsrIrq
 HumaDutPipelineProductStall HumaDutPipelineProductRead HumaDutExMulLookup HumaDutExAluGpr.
From Huma Require Import HumaDutCsrPathAliasWindow HumaDutCsrPathReadBanks HumaDutCsrPathHeld
 HumaDutCsrPathReadFamily HumaDutPipelineZicsrSample HumaDutPipelineZicsrPlain
 HumaDutPipelineZicsrBefore HumaDutPipelineZicsrRetire HumaDutPipelineZicsrResult
 HumaDutPipelineZicsrRead HumaDutPipelineZicsrPermit HumaDutPipelineZicsrRegisters
 HumaDutPipelineZicsrBypass HumaDutPipelineZicsrReadState HumaDutPipelineZicsrValue
 HumaDutGprOrigin HumaDutGprOriginMatch HumaDutSlots HumaDutCsrIrq HumaDutPrf.
Module PipelineZicsrPins.
Import Bus CsrPathAliasWindow CsrPathReadFamily.
Lemma necessary init env s h k i:DutTrace.legal init env s k ->
 run env s h k -> 0<=i<32 -> pending_bit s h i=pending_bit s k i -> restored env s h k i.
Proof.
 intros P D I Eq q Q Ext Last.
 destruct (D q Q) as [R F].
 pose proof (CsrPathAliasWindow.step _ _ _ _ _ (WbRobRetained.prefix _ _ _ _ (S q) P ltac:(lia)) R F I) as W.
 rewrite Ext in W. rewrite Eq,<-W.
 symmetry. apply (CsrPathAliasWindow.stable _ _ _ (S q) k i P ltac:(lia) I).
 - intros u B. apply D;lia.
 - intros u B E _. rewrite (Last u ltac:(lia)) in E. discriminate.
Qed.
Lemma visible init env s h k f:DutTrace.legal init env s k -> (0<h<=k)%nat ->
 run env s h k -> (value_at (fst(s h)) f=value_at (fst(s k)) f <-> CsrPathReadFamily.stable env s h k f).
Proof.
 intros P J D. split;[|exact (CsrPathReadFamily.hold _ _ _ _ _ _ P J D)].
 intro V. destruct f as [c|[]| | ];try exact I.
 - change (sip_ok env s h k). intro B.
   apply (necessary _ _ _ _ _ _ P D);[lia|].
   pose proof (CsrPathReadFamily.span _ _ _ _ _ (CsrPathReadBanks.Shared CsrPathHeld.MIDeleg) P (proj2 J) D) as M.
   change (word (fst(s h)) 235491=word (fst(s k)) 235491) in M.
   cbn [value_at CsrPathAliasRead.value_at] in V. rewrite M in V.
   apply (f_equal (fun z=>Z.testbit z 9)) in V. cbn beta in V.
   rewrite !Z.land_spec in V. change (Z.testbit (word (fst(s k)) 235491) 9=true) in B. rewrite B in V. change (Z.testbit 0x222 9) with true in V.
   rewrite !andb_true_r in V. exact V.
 - change (machine_ok env s h k). unfold machine_ok.
   change (word (fst(s h)) 235487=word (fst(s k)) 235487) in V.
   repeat split;apply (necessary _ _ _ _ _ _ P D);try lia;unfold pending_bit;now rewrite V.
Qed.
Section Trace.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Let f:=PipelineZicsrRegisters.field (bitSlice x 20 32).
Let h:=PipelineZicsrSample.cycle s (Prf.preg old i) j.
Definition registers:=if PipelineZicsrPlain.bypass env s j then True else
 if PipelineZicsrBypass.pending f then CsrPathReadFamily.stable env s h j f
 else PipelineZicsrReadState.visible old f.
Definition result:=PipelineZicsrPlain.bank env s j /\ registers.
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Hypothesis O:PipelineZicsrRetire.operation env s j.
Lemma read (Arb:CsrIrq.arbitration old st): PipelineZicsrReadState.returned env s j <-> registers.
Proof.
 unfold registers. destruct (PipelineZicsrPlain.bypass env s j) eqn:B.
 { rewrite PipelineZicsrPlain.read_exact. unfold PipelineZicsrPlain.register_ok. rewrite B. reflexivity. }
 assert (NZ:bitSlice x 7 12<>0).
 { unfold PipelineZicsrPlain.bypass in B. apply orb_false_iff in B. exact (proj1 (Z.eqb_neq _ _) (proj1 B)). }
 unfold PipelineZicsrReadState.returned. fold old i x f.
 destruct (PipelineZicsrBypass.pending f) eqn:U.
 2:{ split;[intro Y;exact (Y NZ)|intros V _;exact V]. }
 destruct O as (E&T&K&Rest). pose proof (Rest (proj1 (PipelineZicsrPermit.arbitration _ _ _ _ L E N T K) Arb)) as A.
 pose proof (PipelineZicsrValue.related _ _ _ _ L E N) as Rel. fold old i x in Rel.
 pose proof (PipelineZicsrResult.request _ _ _ _ L E N T Arb K A NZ) as Writes.
 assert (W:(0<h<j)%nat /\ run env s h j).
 { refine (PipelineZicsrSample.window _ _ _ _ i f L E T _ _ Writes N
     (PipelineZicsrRead.decoded _ _ _ _ L E N T K A)).
   - fold old. rewrite Rel. exact K.
   - fold old. rewrite Rel. exact (PipelineZicsrRegisters.lookup _ A). }
 assert (Y:PipelineZicsrSample.sample s j i f=value_at (fst(s h)) f).
 { unfold h. destruct f as [c|[]| | ];try discriminate;reflexivity. }
 rewrite Y. unfold old. rewrite (visible _ _ _ h j f (DutEdge.previous _ _ _ _ L) ltac:(destruct W;lia) (proj2 W)).
 split;[intro G;exact (G NZ)|intros V _;exact V].
Qed.
Lemma exact:PipelineZicsrPermit.normal env s j ->
 (PipelineZicsrBefore.result env s j <-> result).
Proof.
 intro Y. pose proof O as (E&T&K&Rest).
 pose proof (proj2 (PipelineZicsrPermit.arbitration _ _ _ _ L E N T K) Y) as A.
 unfold PipelineZicsrBefore.result,result. rewrite PipelineZicsrPlain.bank_exact,(read A). reflexivity.
Qed.
End Trace.
End PipelineZicsrPins.
