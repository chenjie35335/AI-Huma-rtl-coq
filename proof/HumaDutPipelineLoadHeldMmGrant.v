From Huma Require Import HumaDutResultCheck.
From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
Import ReadZero.

From Huma Require Import HumaNative HumaDutBus HumaDutPack HumaDutLdOwnerPins HumaDutExLoadAgPins
 HumaDutExLoadArray.
Import ReadZero Bus Pack LdOwnerPins ExLoadAgPins.
Local Opaque ExLoadAgPins.route LdOwnerPins.route ExLoadArray.base.
From Huma Require Import HumaDutNpcDeepLdWires HumaDutNpcDeepLdEval HumaDutNpcBankCheck.

From Huma Require Import HumaDutPc.
From Huma Require Import HumaDutExLoadBank HumaDutReadBank HumaDutNpcDeepLdIqLsuResult.

From Huma Require Import HumaDutNpcDeepLdIqLsuDataPins HumaDutNpcDeepLdIqLsuDataGate HumaDutExLoadMux.
From Huma Require Import HumaDutNpcDeepLdIqLsuBank HumaDutNpcDeepLdEligible HumaDutPipelineLoadWordMux
 HumaDutGuard HumaDutLoadCore HumaDutNpcDeepLdKeep HumaDutLdOwnerRead.
From Huma Require Import HumaDutNpcDeepLdResponse HumaDutNpcDeepLdMask HumaDutNpcDeepLdWrite
 HumaDutNpcDeepLdIqLsuClean HumaDutPipelineLoadChannel HumaDutExLoadQueue
 HumaDutTrace HumaDutWbRobRetained HumaDutExLoadAgIssue HumaDutExLoadLast.
From Huma Require Import HumaDutNpcDeepLdIqS2Record HumaDutInput HumaDutRetire HumaDutMatchDecodeBus
 HumaDutExLoadResponse HumaDutReadRoute HumaDutPipelineLoadDevicePort HumaDutNpcDeepLdWindow HumaDutNpcDeepLdState.
From Huma Require Import HumaDutEdge HumaNative HumaDutSelect. 
Import LoadLogic ExLoadMux NpcDeepLdEval NpcBankCheck Select.
From Huma Require Import HumaDutPipelineLoadHeldMmClock HumaDutPipelineLoadHeldMmFlag
 HumaDutPipelineLoadHeldMmCtl HumaDutPipelineLoadHeldMmAxi HumaDutPipelineLoadHeldMmPm
 HumaDutPipelinePeripheral HumaDutLoadHistory HumaDutGprOrigin HumaDutGprOriginMatch
 HumaDutSlots HumaDutPipelineLoadBoundary HumaDutExMulProduct HumaDutPipelineLoadExtract.
From Huma Require Import HumaDutPipelineLoadHeldMmFinal HumaDutPipelineLoadSplit
 HumaDutPipelineLoadHeldWindow HumaDutPipelineLoadHeldAutomatic HumaDutExLoadRetire.
From Huma Require Import HumaDutPipelineLoadHeldMmSplit HumaDutPipelineLoadHeldMmHistory
 HumaDutPipelineLoadHeldMmGates HumaDutPipelineLoadHeldMmReq HumaDutPipelineLoadHeldMmExact
 HumaDutExLoadPort HumaDutExLoadMeta HumaDutExLoadArray HumaDutExLoadAgUpdate HumaDutExLoadAgHistory
 HumaDutExLoadAgFinal HumaDutLoadHistory HumaDutPipelineLoadField HumaDutPipelinePulseFinal
 HumaDutPriority HumaDutStqFastTypeQNoA HumaDutLdEnable HumaDutLdOwnerHistory HumaDutStore.
From Huma Require Import HumaDutPipelineLoadHeldMmOwner HumaDutPipelineLoadHeldMmReduce
 HumaDutPipelineLoadHeldMmLdq HumaDutCapture HumaDutNpcDeepLdIqLsuSticky.
Import NativeStore PipelineLoadHeldMmReq.
From Huma Require Import HumaDutPipelineLoadHeldMmUncFinal HumaDutPipelineLoadHeldMmUncRoute.
From Huma Require Import HumaDutPipelineLoadHeldMmGap HumaDutPipelineLoadHeldMmUnc HumaDutPipelineLoadHeldMmUncEdge
 HumaDutPipelineLoadHeldMmUncStart HumaDutPipelineLoadHeldMmFlag HumaDutLdOwnerUpdate.
From Huma Require Import HumaDutPipelineLoadHeldMmEncoded HumaDutPipelineLoadHeldMmPriority
 HumaDutNpcDeepLdMmio HumaDutExLoadBits HumaDutReclaim HumaDutRobFlags HumaDutStqFastTypeScGrow
 HumaDutStqFastTypeScPrefix HumaDutArbBus.
Module PipelineLoadHeldMmGrant.
Import StqFastTypeScPrefix StqFastTypeScGrow PipelineLoadHeldMmPriority PipelineLoadHeldMmEncoded ExLoadBits.
Definition pre:=L 129067 380 140.
Definition neg:=L 129068 381 564.
Section Logic.
Variables d st:State.
Hypothesis H:observed d st.
Lemma prefix:span (req st) 64 (word st (id pre)).
Proof.
 pose proof (stage_one _ _ H) as V0.
 pose proof (expand _ _ H (req st) (L 129061 359 82) 64 2 (L 129062 360 80) ltac:(vm_compute;auto) ltac:(lia) ltac:(lia) ltac:(vm_compute;reflexivity) V0) as V1.
 pose proof (expand _ _ H (req st) (L 129062 360 80) 64 4 (L 129063 360 447) ltac:(vm_compute;auto) ltac:(lia) ltac:(lia) ltac:(vm_compute;reflexivity) V1) as V2.
 pose proof (expand _ _ H (req st) (L 129063 360 447) 64 8 (L 129065 365 107) ltac:(vm_compute;auto) ltac:(lia) ltac:(lia) ltac:(vm_compute;reflexivity) V2) as V3.
 pose proof (expand _ _ H (req st) (L 129065 365 107) 64 16 (L 129066 378 17) ltac:(vm_compute;auto) ltac:(lia) ltac:(lia) ltac:(vm_compute;reflexivity) V3) as V4.
 pose proof (expand _ _ H (req st) (L 129066 378 17) 64 32 (L 129067 380 140) ltac:(vm_compute;auto) ltac:(lia) ltac:(lia) ltac:(vm_compute;reflexivity) V4) as V5.
 exact V5.
Qed.
Lemma picked i:0<=i<64 -> chosen st i=Z.testbit (single (req st) (word st (id pre))) i.
Proof.
 intro I.
 assert (W:atwidth pre 64) by (vm_compute;repeat constructor;discriminate).
 assert (D:drives neg 64 (invert (RV.resize 64 (up pre 64 1)))) by (vm_compute;reflexivity).
 assert (M:drives selected 64 (both (ArbBus.expr NpcDeepLdMmio.bank) (op neg))) by (vm_compute;reflexivity).
 pose proof (rising d st H pre 64 1 W ltac:(lia) ltac:(lia)) as U.
 pose proof (inverted d st _ _ _ (sized d st 64 _ _ ltac:(lia) (from_good d st _ _ _ U))) as A.
 pose proof (drive d st H neg 64 _ _ ltac:(lia) D A) as B.
 pose proof (referenced d st H neg 64 _ (width_of _ _ _ D) B) as C.
 pose proof (ArbBus.evaluate _ _ _ H NpcDeepLdMmio.valid) as Raw.
 rewrite NpcDeepLdMmio.width in Raw.
 pose proof (drive d st H selected 64 _ _ ltac:(lia) M
   (conjunction d st _ _ _ _ _ (from_good _ _ _ _ _ Raw) C) i I) as F.
 unfold single. rewrite !Z.mod_pow2_bits_low,Z.land_spec,Z.lnot_spec by lia.
 rewrite Z.mod_pow2_bits_low by lia. exact F.
Qed.
Lemma active:flag st 157114=true -> Z.testbit (word st (id pre)) 63=true.
Proof.
 intro Y.
 assert (A:proper 1 (t pre 64 63)) by (vm_compute;repeat constructor;discriminate).
 assert (W:atwidth (L 157113 104 795) 1) by (vm_compute;repeat constructor;discriminate).
 assert (D:drives (L 157114 381 565) 1 (la (tap_expr 1 (t pre 64 63)) (node 157113))) by (vm_compute;reflexivity).
 pose proof (ReadRoute.bit_value _ _ _ _ (logical _ _ H _ _ _ _ _ D (RobFlags.bit_at _ _ H _ A)
   (tap_bit _ _ H _ _ _ W))) as V. cbv [id] in V.
 rewrite V in Y. rewrite <-Reclaim.extract by lia. exact (proj1 (andb_prop _ _ Y)).
Qed.
Theorem grant:flag st 157114=true ->
 let q:=PipelineLoadHeldMmLdq.idx st in 0<=q<64 /\ Z.testbit (word st 129069) q=true.
Proof.
 intro A. destruct (earliest _ _ prefix (active A)) as [x [X [W P]]].
 pose proof (encoded _ _ H x X (fun i I=>eq_trans (picked i I) (P i I))) as V.
 change (PipelineLoadHeldMmLdq.idx st=x) in V. cbv zeta. rewrite V.
 split;[exact X|]. change (chosen st x=true). rewrite (picked _ X),(P _ X). apply Z.eqb_refl.
Qed.
End Logic.
End PipelineLoadHeldMmGrant.
