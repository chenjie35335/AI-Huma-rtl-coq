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
Module PipelineDataPermLeaf.
Import PipelineDataPermGate PipelineDataGap.
Lemma accept z l p sr wr:
 HumaPtw.sv32_kind z l=HumaPtw.Leaf ->
 good_access (bitSlice z 0 8) p sr wr=true -> leaf z l p sr wr=true.
Proof.
 unfold HumaPtw.sv32_kind. destruct (Z.testbit z 0) eqn:V;[|discriminate].
 destruct (negb (Z.testbit z 1) && Z.testbit z 2) eqn:W;[discriminate|].
 destruct (Z.testbit z 1 || Z.testbit z 3) eqn:R;[|destruct (l && negb (HumaPtw.pointer_reserved z));discriminate].
 destruct (l && negb (bitSlice z 10 20=?0)) eqn:E;[discriminate|].
 intros _. unfold leaf,good_access,reject0. rewrite V,andb_comm with (b1:=Z.testbit z 2) (b2:=negb _),W,R.
 rewrite (bitSlice_alt z 0 8) by lia. unfold bitSlice'. rewrite Z.div_1_r.
 intros H. refine (eq_trans _ H). destruct l,wr;cbn [andb negb] in E|-*;repeat rewrite Z.mod_pow2_bits_low by lia;
 try (apply negb_false_iff in E; rewrite E); btauto.
Qed.
Definition permit z p sr wr:=permission (bitSlice z 65 97) (bitSlice z 0 32) p sr wr=true.
Lemma packet init env s j p sr wr (L:DutTrace.legal init env s (S j)):
 let st:=fst(s(S j)) in
 PtwValid.ready st PtwValid.data_c=true ->
 good_access (word st 271555) p sr wr=true ->
 permit (PtwAligned.packet st false) p sr wr.
Proof.
 intros st R A. destruct (PtwResult.response_spec _ _ _ _ false L R) as [(_&_&_&X&_)|(K&_&_&X&_)].
 - change (word st 271555=0) in X. rewrite X in A.
   unfold good_access in A. rewrite orb_true_r in A. discriminate.
 - change (word st 271555=bitSlice (PtwResult.final_pte (PtwAligned.packet st false)) 0 8) in X. rewrite X in A.
   pose proof (accept _ _ _ _ _ K A) as V.
   pose proof (proj1 (proj2 (proj2 (PtwAligned.aligned _ _ _ _ false L R)))) as E.
   unfold PtwResult.final_pte,PtwResult.upper in V. rewrite E in V.
   unfold permit,permission,st. unfold PtwObserved.pte in V.
   destruct (HumaWalkChecker.dut_descend _);exact V.
Qed.
End PipelineDataPermLeaf.
