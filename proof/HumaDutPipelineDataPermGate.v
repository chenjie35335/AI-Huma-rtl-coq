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
Module PipelineDataPermGate.
Import PipelineDataPermPins.
Definition reject0 p sr (wr:bool):=if wr then negb (Z.testbit p 2)
 else negb (Z.testbit p 1) && negb (Z.testbit sr 19 && Z.testbit p 3).
Definition good_access p mode sr (wr:bool):=
 negb ((((reject0 p sr wr || ((mode=?0) && negb (Z.testbit p 4))) ||
    (((mode=?1) && Z.testbit p 4) && negb (Z.testbit sr 18))) || negb (Z.testbit p 6))
   || (wr && negb (Z.testbit p 7))).
Definition flags st r:=bitSlice (word st (id (xl r))) 0 8.
Lemma check d st r wr : observed d st -> route r wr ->
 PtwDPaths.sense st (id (code r),0)=true ->
 good_access (flags st r) (effective st false) (word st 235490) wr=true.
Proof.
 intros H (Code&Allow&Last&J&A&I&G&C&B&Us&N&F&D&T&Op).
 assert (Z:forall j,0<=j<8 -> ev d st (attr r j)=value 1 (Z.b2z (Z.testbit (flags st r) j))).
 { intros j J0. unfold flags. rewrite bitSlice_alt by lia. unfold bitSlice'.
   change (8-0) with 8. rewrite Z.div_1_r,Z.mod_pow2_bits_low by lia.
   exact (PtwAccess.one _ _ H _ 29 _ _ j T ltac:(lia) ltac:(lia)). }
 assert (R:located 8 903 93916 2) by (vm_compute;auto).
 pose proof (PtwAccess.zero _ _ H _ _ _ _ _ _ Us R) as Z0.
 pose proof (invert _ _ H _ _ _ _ _ N (Z 4 ltac:(lia))) as NU.
 pose proof (invert _ _ H _ _ _ _ _ A (Z 6 ltac:(lia))) as NA.
 pose proof (land _ _ H _ _ _ _ _ _ _ B Z0 NU) as Y.
 assert (O:PhysicalGuard.read d st (id(reject r)) (reject0 (flags st r) (word st 235490) wr)).
 { unfold reject0. destruct wr.
   - exact (invert _ _ H _ _ _ _ _ Op (Z 2 ltac:(lia))).
   - destruct Op as (W&U&M&L).
     pose proof (invert _ _ H _ _ _ _ _ U (Z 1 ltac:(lia))) as X.
     pose proof (land _ _ H _ _ _ _ _ _ _ L (PtwAccess.one _ _ H 235490 32 848 849 19
       ltac:(vm_compute;auto) ltac:(lia) ltac:(lia)) (Z 3 ltac:(lia))) as E.
     exact (land _ _ H _ _ _ _ _ _ _ W X (invert _ _ H _ _ _ _ _ M E)). }
 pose proof (lor _ _ H _ _ _ _ _ _ _ C O Y) as X.
 pose proof (equal _ _ H _ _ _ 2 (node 93916) (RV.lit 2 1) _ 1 D
    (PhysicalPc.get _ _ H _ _ _ _ R) ltac:(split;[lia|reflexivity])) as E.
 pose proof (land _ _ H _ _ _ _ _ _ _ F E (Z 4 ltac:(lia))) as SU.
 pose proof (land _ _ H _ _ _ _ _ _ _ G SU (proj1 (proj2 (PtwData.common _ _ H)))) as S0.
 pose proof (lor _ _ H _ _ _ _ _ _ _ I X S0) as X1.
 pose proof (lor _ _ H _ _ _ _ _ _ _ J X1 NA) as X2.
 assert (AL:PhysicalGuard.read d st (id(yes r)) (good_access (flags st r) (effective st false) (word st 235490) wr)).
 { unfold good_access. rewrite <- (privilege _ _ H). destruct wr.
   - destruct Last as [U V]. exact (invert _ _ H _ _ _ _ _ Allow
      (lor _ _ H _ _ _ _ _ _ _ U X2 (invert _ _ H _ _ _ _ _ V (Z 7 ltac:(lia))))).
   - rewrite andb_false_l,orb_false_r. rewrite Last in Allow. exact (invert _ _ H _ _ _ _ _ Allow X2). }
 pose proof (MatchFtqBus.same _ _ _ _ _ (LoadLogic.mux _ _ H _ _ _ _ _ _ _ _ 1 2 Code ltac:(lia) AL
    ltac:(split;[lia|reflexivity]) ltac:(split;[lia|reflexivity]))) as V.
 unfold PtwDPaths.sense. cbn [fst snd]. rewrite V. destruct (good_access _ _ _ _);[auto|discriminate].
Qed.
End PipelineDataPermGate.
