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
From Huma Require Import HumaDutPipelineZicsrPins HumaDutSeip.
Module PipelineZicsrEndpoints.
Import Bus CsrPathAliasWindow CsrPathReadFamily.
Definition same s h j b:=pending_bit s h b=pending_bit s j b.
Definition bits s h j f:=match f with
 | Changing CsrPathAliasRead.MIP => same s h j 11 /\ same s h j 9 /\ same s h j 7
 | Changing CsrPathAliasRead.SIP => Z.testbit (word (fst(s j)) 235491) 9=true -> same s h j 9
 | _ => True end.
Lemma endpoints init env s h j f:DutTrace.legal init env s j -> (h<=j)%nat ->
 run env s h j -> (CsrPathReadFamily.stable env s h j f <-> bits s h j f).
Proof.
 intros L J R.
 assert (B:forall b,0<=b<32 -> (restored env s h j b <-> same s h j b)).
 { intros b Q. split.
   - intro H. symmetry. exact (CsrPathAliasWindow.stable _ _ _ _ _ _ L J Q R H).
   - exact (PipelineZicsrPins.necessary _ _ _ _ _ _ L R Q). }
 destruct f as [c|[]| | ];try reflexivity.
 - cbn [CsrPathReadFamily.stable]. unfold sip_ok. rewrite (B 9 ltac:(lia)). reflexivity.
 - cbn [CsrPathReadFamily.stable]. unfold machine_ok.
   rewrite (B 11 ltac:(lia)),(B 9 ltac:(lia)),(B 7 ltac:(lia)). reflexivity.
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
 if PipelineZicsrBypass.pending f then bits s h j f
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
 rewrite <- (endpoints _ _ _ h j f (DutEdge.previous _ _ _ _ L) ltac:(destruct W;lia) (proj2 W)).
 pose proof (PipelineZicsrPins.read _ _ _ _ L N (conj E (conj T (conj K Rest))) Arb) as V.
 unfold PipelineZicsrPins.registers,PipelineZicsrReadState.returned in V. fold old i x f h in V. rewrite B,U in V. exact V.
Qed.
Lemma exact:PipelineZicsrPermit.normal env s j ->
 (PipelineZicsrBefore.result env s j <-> result).
Proof.
 intro Y. pose proof O as (E&T&K&Rest).
 pose proof (proj2 (PipelineZicsrPermit.arbitration _ _ _ _ L E N T K) Y) as A.
 unfold PipelineZicsrBefore.result,result. rewrite PipelineZicsrPlain.bank_exact,(read A). reflexivity.
Qed.
Definition unchanged b:=Bool.eqb (pending_bit s h b) (pending_bit s j b).
Definition safe_read:=PipelineZicsrPlain.bypass env s j ||
 match f with
 | Changing CsrPathAliasRead.SIP => negb (Z.testbit (word old 235491) 9) || unchanged 9
 | Changing CsrPathAliasRead.MIP => unchanged 11 && unchanged 9 && unchanged 7
 | _ => false end.
Definition simple:=safe_read && PipelineZicsrPlain.direct env s j.
Lemma safe:safe_read=true -> registers.
Proof.
 unfold safe_read,registers. destruct (PipelineZicsrPlain.bypass env s j);[auto|].
 generalize f. intros [c|[]| | ];try (intros H;change (false=true) in H;discriminate H).
 - change (negb (Z.testbit (word old 235491) 9) || unchanged 9=true ->
      Z.testbit (word old 235491) 9=true -> same s h j 9).
   intros B H. rewrite H in B. exact (proj1 (Bool.eqb_true_iff _ _) B).
 - change (unchanged 11 && unchanged 9 && unchanged 7=true ->
      same s h j 11 /\ same s h j 9 /\ same s h j 7).
   unfold unchanged,same. rewrite !andb_true_iff,!Bool.eqb_true_iff. tauto.
Qed.
Lemma clean:simple=true -> (result <-> Seip.stable (env j) old).
Proof.
 unfold simple,result,PipelineZicsrPlain.bank. rewrite andb_true_iff.
 intros [B D]. rewrite D. split;[intros [H _];exact H|intro H;exact (conj H (safe B))].
Qed.
End Trace.
End PipelineZicsrEndpoints.
