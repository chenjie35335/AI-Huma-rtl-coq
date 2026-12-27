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
From Huma Require Import HumaDutBus HumaDutSlots.
Import Bus.
From Huma Require Import HumaDutLoadCore HumaDutInput HumaDutStq HumaDutRobFlags
  HumaDutReclaim HumaDutReadRoute.
From Huma Require Import HumaDutPtwNext HumaDutEdge HumaDutEdgeRetire HumaDutReadZero
  HumaDutPc HumaDutRetire.
From Huma Require HumaWalkChecker.
Import ReadZero LoadLogic PtwNext.
From Huma Require Import HumaDutPtwNextEdge.
Import PtwEdge.
From Huma Require Import HumaDutPtwNextLevel HumaDutPtwNextReg.
From Huma Require Import HumaDutPtwNextVpn.
From Huma Require Import HumaDutPtwNextAddress.
Import PtwAddress.
From Huma Require Import HumaDutPtwNextHit.
Import PtwHit.
From Huma Require Import HumaDutPtwNextState.
Import PtwState.
From Huma Require Import HumaDutPtwNextFsm HumaDutPtwNextRoute.
Import PtwFsm PtwRoute PtwVpn.
From Huma Require Import HumaDutPtwNextPacket.
Import PtwPacket.
From Huma Require Import HumaDutPtwNextClient.
Import PtwClient.
From Huma Require Import HumaDutPtwNextSave HumaDutReadTree.
Import PtwSave.
From Huma Require Import HumaDutPtwNextPublish HumaDutPtwNextHistory HumaDutPtwNextPair.
Import PtwPublish PtwHistory PtwPair.
From Huma Require Import HumaDutPtwNextResponse.
Import PtwResponse.
From Huma Require Import HumaDutPtwNextValid HumaDutPtwNextKeep HumaDutPtwNextAligned.
From Huma Require Import HumaDutPtwNextControl HumaDutPtwNextTags HumaDutPtwNextClass.
Import PtwControl PtwTags PtwClass.
From Huma Require Import HumaDutPtwNextPayload HumaDutMatchFtqLogic.
From Huma Require HumaWalkPte HumaPtw.
Import PtwPayload.
From Huma Require Import HumaDutPtwNextResult.
From Huma Require HumaPtwAccess.
From Huma Require Import HumaDutPtwNextAccess.
Import PtwAccess.
From Coq Require Import btauto.Btauto.
From Huma Require Import HumaDutPtwNextData HumaDutPtwNextDPaths HumaDutStqWrite.
From Huma Require Import HumaDutPipelineDataPermPins.
From Huma Require Import HumaDutPipelineDataPermGate HumaDutPipelineDataGap HumaDutPtwNextObserved.
From Huma Require Import HumaDutPipelineDataPermLeaf.
Module PipelineDataDeniedLeaf.
Import PipelineDataPermGate PipelineDataGap PipelineDataPermLeaf.
Lemma accept z l p sr wr:
 leaf z l p sr wr=true -> HumaPtw.sv32_kind z l=HumaPtw.Leaf /\
 good_access (bitSlice z 0 8) p sr wr=true.
Proof.
 intro A. assert (B:HumaPtw.sv32_kind z l=HumaPtw.Leaf).
 { unfold leaf in A. apply andb_prop in A as [A _]. apply andb_prop in A as [A _].
   unfold HumaPtw.sv32_kind. rewrite andb_comm with (b1:=negb (Z.testbit z 1)) (b2:=Z.testbit z 2).
   destruct l;[apply andb_prop in A as [A M]|];apply andb_prop in A as [A R];
   apply andb_prop in A as [V W];apply negb_true_iff in W;rewrite V,W,R;[rewrite M|];reflexivity. }
 split;[exact B|].
 unfold leaf in A. unfold good_access,reject0.
 rewrite bitSlice_alt by lia. unfold bitSlice'. rewrite Z.div_1_r.
 apply andb_prop in A as [A Y]. apply andb_prop in A as [_ A].
 destruct l,wr;cbn [andb negb] in A,Y|-*;repeat rewrite Z.mod_pow2_bits_low by lia;
   repeat match goal with
   | H: _ && _ = true |- _ => apply andb_prop in H as [? ?]
   | H: _ || _ = true |- _ => apply orb_true_iff in H as [?|?]
   end; repeat match goal with | H:negb _=true |- _ => apply negb_true_iff in H end;
   repeat match goal with | H:?x=true |- context[?x]=>rewrite H | H:?x=false |- context[?x]=>rewrite H end;try discriminate;btauto.
Qed.
Lemma packet init env s j p sr wr (L:DutTrace.legal init env s (S j)):
 let st:=fst(s(S j)) in
 PtwValid.ready st PtwValid.data_c=true ->
 permit (PtwAligned.packet st false) p sr wr ->
 flag st 271550=false /\ good_access (word st 271555) p sr wr=true.
Proof.
 intros st R P.
 pose proof (proj1 (proj2 (proj2 (PtwAligned.aligned _ _ _ _ false L R)))) as E.
 assert (X:leaf (PtwResult.final_pte (PtwAligned.packet st false)) (PtwResult.upper (PtwAligned.packet st false)) p sr wr=true).
 { unfold PtwResult.final_pte,PtwResult.upper,st. rewrite E.
   unfold permit,permission,st in P. unfold PtwObserved.pte.
   destruct (HumaWalkChecker.dut_descend _);exact P. }
 destruct (accept _ _ _ _ _ X) as [K A].
 destruct (PtwResult.response_spec _ _ _ _ false L R) as [(Y&_)|(_&F&_&D&_)].
 - unfold st in K. congruence.
 - change (word st 271550=0) in F.
   change (word st 271555=bitSlice (PtwResult.final_pte (PtwAligned.packet st false)) 0 8) in D.
   unfold flag. rewrite F,D. auto.
Qed.
End PipelineDataDeniedLeaf.
