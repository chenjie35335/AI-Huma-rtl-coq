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
From Huma Require Import HumaDutPtwNextThreshold HumaDutPtwNextSelect HumaDutPtwNextTranslated HumaDutPtwNextLookupFault
  HumaDutPtwNextLookupRecords.
Module PipelineFetchOtherPerm.
Definition other st := (word st 235493=?0)=false /\ (word st 235493=?1)=false.
Definition denied2 st:=denied st true PA.Fetch PA.User && denied st true PA.Fetch PA.Supervisor.
Definition expected2 st:=expected st true PA.Fetch PA.User && expected st true PA.Fetch PA.Supervisor.
Definition allowed2 st:=allowed st true PA.Fetch PA.User || allowed st true PA.Fetch PA.Supervisor.

Lemma fault d st : observed d st -> other st ->
  flag st 160041 = denied2 st.
Proof.
  intros H [P Q].
  pose proof (one _ _ H 271564 8 874 312 3 ltac:(vm_compute;auto) ltac:(lia) ltac:(lia)) as X.
  pose proof (one _ _ H 271564 8 874 312 4 ltac:(vm_compute;auto) ltac:(lia) ltac:(lia)) as U.
  pose proof (one _ _ H 271564 8 874 312 6 ltac:(vm_compute;auto) ltac:(lia) ltac:(lia)) as A.
  pose proof (invert _ _ H 160025 14 318 (tap_expr 1 (Tap 271564 8 (Some 3) 874 312)) _ ltac:(vm_compute;reflexivity) X) as NX.
  pose proof (invert _ _ H 160029 14 321 (tap_expr 1 (Tap 271564 8 (Some 4) 874 312)) _ ltac:(vm_compute;reflexivity) U) as NU.
  pose proof (invert _ _ H 160035 14 322 (tap_expr 1 (Tap 271564 8 (Some 6) 874 312)) _ ltac:(vm_compute;reflexivity) A) as NA.
  pose proof (zero _ _ H 160028 8 901 235493 848 852 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto)) as Us.
  pose proof (equal _ _ H 160032 8 902 2 (node 235493) (RV.lit 2 1) _ 1 ltac:(vm_compute;reflexivity)
    (PhysicalPc.get _ _ H 235493 2 848 852 ltac:(vm_compute;auto)) ltac:(split;[lia|reflexivity])) as Su.
  pose proof (land _ _ H 160030 58 132 (node 160028) (node 160029) _ _ ltac:(vm_compute;reflexivity) Us NU) as GU.
  pose proof (lor _ _ H 160031 96 187 (node 160025) (node 160030) _ _ ltac:(vm_compute;reflexivity) NX GU) as Y.
  pose proof (land _ _ H 160033 32 420 (node 160032) (tap_expr 1 (Tap 271564 8 (Some 4) 874 312))
    _ _ ltac:(vm_compute;reflexivity) Su U) as GS.
  pose proof (lor _ _ H 160034 105 673 (node 160031) (node 160033) _ _ ltac:(vm_compute;reflexivity) Y GS) as Z0.
  pose proof (lor _ _ H 160036 110 170 (node 160034) (node 160035) _ _ ltac:(vm_compute;reflexivity) Z0 NA) as F.
  pose proof (invert _ _ H 160039 115 268 (node 160036) _ ltac:(vm_compute;reflexivity) F) as N.
  pose proof (invert _ _ H 160040 119 293 (node 160039) _ ltac:(vm_compute;reflexivity) N) as N0.
  pose proof (lor _ _ H 160041 122 282 (node 271559) (node 160040) _ _ ltac:(vm_compute;reflexivity)
    (tap_bit _ _ H 271559 874 307 ltac:(vm_compute;auto)) N0) as V.
  rewrite (ReadRoute.bit_value _ _ _ _ V),P,Q.
  unfold denied2,denied,allowed,PA.permitted. change (saved st true Perm) with (word st 271564).
  change (saved st true Fault =? 1) with (flag st 271559).
  btauto.
Qed.
Lemma spec start env snaps j : DutTrace.legal start env snaps (S j) ->
  let st:=fst (snaps (S j)) in
  PtwValid.ready st PtwValid.inst_c=true -> denied2 st=expected2 st.
Proof.
  intros L st R. unfold denied2,expected2.
  exact (f_equal2 andb (proj2 (permission _ _ _ _ true PA.Fetch PA.User L R))
      (proj2 (permission _ _ _ _ true PA.Fetch PA.Supervisor L R))).
Qed.
Lemma result start env snaps j : DutTrace.legal start env snaps (S j) ->
  let st:=fst (snaps (S j)) in
  PtwValid.ready st PtwValid.inst_c=true -> other st -> flag st 160041=expected2 st.
Proof.
  intros L st R M. destruct (Frame.at_edge _ _ _ _ L) as [d H].
  exact (eq_trans (fault _ _ H M) (spec _ _ _ _ L R)).
Qed.

Lemma permission d st src : observed d st -> other st ->
  PtwTranslated.carried st src ->
  flag st 160018 = negb (allowed2 src).
Proof.
  intros H [P Q] [_ [_ Z1]].
  pose proof (one _ _ H 160008 29 406 679 3 ltac:(vm_compute;auto) ltac:(lia) ltac:(lia)) as X.
  pose proof (one _ _ H 160008 29 406 679 4 ltac:(vm_compute;auto) ltac:(lia) ltac:(lia)) as U.
  pose proof (one _ _ H 160008 29 406 679 6 ltac:(vm_compute;auto) ltac:(lia) ltac:(lia)) as A.
  pose proof (invert _ _ H 160009 413 63 (tap_expr 1 (Tap 160008 29 (Some 3) 406 679)) _ ltac:(vm_compute;reflexivity) X) as NX.
  pose proof (invert _ _ H 160011 413 64 (tap_expr 1 (Tap 160008 29 (Some 4) 406 679)) _ ltac:(vm_compute;reflexivity) U) as NU.
  pose proof (invert _ _ H 160017 413 66 (tap_expr 1 (Tap 160008 29 (Some 6) 406 679)) _ ltac:(vm_compute;reflexivity) A) as NA.
  pose proof (zero _ _ H 160010 8 899 235493 848 852 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto)) as Us.
  pose proof (equal _ _ H 160014 8 900 2 (node 235493) (RV.lit 2 1) _ 1 ltac:(vm_compute;reflexivity)
    (PhysicalPc.get _ _ H 235493 2 848 852 ltac:(vm_compute;auto)) ltac:(split;[lia|reflexivity])) as Su.
  pose proof (land _ _ H 160012 415 888 (node 160010) (node 160011) _ _ ltac:(vm_compute;reflexivity) Us NU) as GU.
  pose proof (lor _ _ H 160013 417 213 (node 160009) (node 160012) _ _ ltac:(vm_compute;reflexivity) NX GU) as Y.
  pose proof (land _ _ H 160015 413 65 (node 160014) (tap_expr 1 (Tap 160008 29 (Some 4) 406 679))
    _ _ ltac:(vm_compute;reflexivity) Su U) as GS.
  pose proof (lor _ _ H 160016 419 103 (node 160013) (node 160015) _ _ ltac:(vm_compute;reflexivity) Y GS) as Z0.
  pose proof (lor _ _ H 160018 424 28 (node 160016) (node 160017) _ _ ltac:(vm_compute;reflexivity) Z0 NA) as F.
  rewrite (ReadRoute.bit_value _ _ _ _ F),P,Q.
  unfold allowed2,allowed,PA.permitted. rewrite <- Z1,bitSlice_alt by lia. unfold bitSlice',PtwThreshold.payload.
  rewrite Z.div_1_r. repeat rewrite Z.mod_pow2_bits_low by lia;
    cbn [PA.mode_code Z.eqb Pos.eqb];btauto.
Qed.
Theorem lookup d st start env snaps j :
  observed d st -> routed d st -> PtwSelect.valid st -> flag st 160114=true ->
  other st ->
  DutTrace.legal start env snaps (S j) -> let src:=fst (snaps (S j)) in
  PtwValid.ready src (PtwKeep.cust true)=true -> PtwTranslated.carried st src ->
  flag st 160122=expected2 src /\
  PtwLookupRecords.translated st (PtwAligned.packet src true).
Proof.
  intros H U V R M L src B C.
  pose proof (eq_trans (PtwLookupFault.decision _ _ H U V R) (permission _ _ _ H M C)) as D.
  split.
  - pose proof (spec _ _ _ _ L B) as E.
    fold src in E. rewrite <- E,D. unfold denied2,denied,allowed2.
    destruct (PtwResult.response_spec _ _ _ _ true L B) as [(_ & F & _ & P & _)|(_ & F & _)];
      fold src in F;rewrite F;[unfold allowed;fold src in P;rewrite P;reflexivity|change (0=?1) with false;btauto].
  - apply (PtwTranslated.translated _ _ _ _ _ _ H U V L B C).
    rewrite D. destruct (PtwResult.response_spec _ _ _ _ true L B) as [(_ & F & _ & P & _)|(_ & F & _)].
    + unfold allowed2,allowed. fold src in P. rewrite P. discriminate.
    + intro. exact F.
Qed.

End PipelineFetchOtherPerm.
