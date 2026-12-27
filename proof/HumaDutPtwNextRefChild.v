From Coq Require Import btauto.Btauto.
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
From Huma Require Import HumaDutReadRoute HumaDutArbBus HumaDutReadTree.
From Huma Require Import HumaDutPtwNextThreshold HumaDutPtwNextAddress HumaDutMatchFtqLogic.
From Huma Require Import HumaDutPtwNextSelect.
From Huma Require Import HumaDutStqWrite.
From Huma Require Import HumaDutPtwNextPacked HumaDutPtwNextSelectCheck
  HumaDutWalkNextBarePhase HumaDutWalkNextBareIdle HumaDutPtwNextLookupRecords.
From Huma Require Import HumaDutPtwNextPpn HumaDutPtwNextResult HumaDutPtwNextPayload
  HumaDutPtwNextAligned HumaDutPtwNextObserved HumaDutPtwNextKeep HumaDutPtwNextValid
  HumaDutPtwNextPage HumaDutPtwNextDirect.
From Huma Require HumaWalkChecker.
From Huma Require Import HumaDutCsrIrq HumaDutPtwNextTranslated.
From Huma Require Import HumaDutPtwNextGate HumaDutPtwNextHit HumaDutPtwNextAccess HumaDutPtwNextPhysical.
From Huma Require HumaWalkChecker HumaPtw HumaPtwAccess.
From Huma Require Import HumaDutPtwNextRefFault.
Module PtwRefChild.
Import PtwRefFault PtwAccess.
Lemma circuit d st : observed d st ->
  flag st 224581=check (word st 104515) false (word st 232776).
Proof.
  intro H. destruct (modes _ _ H) as [G213928 G208616].
  pose proof (one _ _ H 104515 32 105 110 0 ltac:(vm_compute;auto) ltac:(lia) ltac:(lia)) as F0.
  pose proof (one _ _ H 104515 32 105 110 2 ltac:(vm_compute;auto) ltac:(lia) ltac:(lia)) as F2.
  pose proof (one _ _ H 104515 32 105 110 1 ltac:(vm_compute;auto) ltac:(lia) ltac:(lia)) as F1.
  pose proof (PtwGate.gate _ _ H (ReadZero.L 208849 109 837) (tap_expr 1 (Tap 104515 32 (Some 1) 105 110)) _ ltac:(vm_compute;reflexivity) F1) as G208849.
  pose proof (PtwGate.both _ _ H (ReadZero.L 208854 115 24) (tap_expr 1 (Tap 104515 32 (Some 2) 105 110)) (node 208849) _ _
    ltac:(vm_compute;reflexivity) F2 G208849) as G208854.
  pose proof (PtwGate.gate _ _ H (ReadZero.L 208861 119 184) (node 208854) _ ltac:(vm_compute;reflexivity) G208854) as G208861.
  pose proof (PtwGate.both _ _ H (ReadZero.L 208872 122 156) (tap_expr 1 (Tap 104515 32 (Some 0) 105 110)) (node 208861) _ _
    ltac:(vm_compute;reflexivity) F0 G208861) as G208872.
  pose proof (good_tap _ _ H 2 (Tap 104515 32 (Some 30) 105 110) ltac:(lia)
    ltac:(vm_compute;repeat constructor;discriminate)) as F30.
  pose proof (PtwRefFault.reduce _ _ H 208874 109 838 _ (tap_expr 2 (Tap 104515 32 (Some 30) 105 110)) _ ltac:(vm_compute;reflexivity) F30) as G208874.
  pose proof (PtwGate.gate _ _ H (ReadZero.L 208875 115 25) (node 208874) _ ltac:(vm_compute;reflexivity) G208874) as G208875.
  pose proof (PtwGate.both _ _ H (ReadZero.L 208876 124 270) (node 208872) (node 208875) _ _
    ltac:(vm_compute;reflexivity) G208872 G208875) as G208876.
  pose proof (one _ _ H 104515 32 105 110 3 ltac:(vm_compute;auto) ltac:(lia) ltac:(lia)) as F3.
  pose proof (PtwGate.either _ _ H (ReadZero.L 208896 109 839) (tap_expr 1 (Tap 104515 32 (Some 1) 105 110)) (tap_expr 1 (Tap 104515 32 (Some 3) 105 110)) _ _
    ltac:(vm_compute;reflexivity) F1 F3) as G208896.
  pose proof (PtwGate.both _ _ H (ReadZero.L 224570 129 800) (node 208876) (node 208896) _ _
    ltac:(vm_compute;reflexivity) G208876 G208896) as G224570.
  pose proof (one _ _ H 104515 32 105 110 6 ltac:(vm_compute;auto) ltac:(lia) ltac:(lia)) as F6.
  pose proof (PtwGate.both _ _ H (ReadZero.L 224573 131 57) (node 224570) (tap_expr 1 (Tap 104515 32 (Some 6) 105 110)) _ _
    ltac:(vm_compute;reflexivity) G224570 F6) as G224573.
  pose proof (one _ _ H 104515 32 105 110 4 ltac:(vm_compute;auto) ltac:(lia) ltac:(lia)) as F4.
  pose proof (PtwGate.gate _ _ H (ReadZero.L 208917 109 840) (tap_expr 1 (Tap 104515 32 (Some 4) 105 110)) _ ltac:(vm_compute;reflexivity) F4) as G208917.
  pose proof (PtwGate.both _ _ H (ReadZero.L 208920 115 26) (node 213928) (node 208917) _ _
    ltac:(vm_compute;reflexivity) G213928 G208917) as G208920.
  pose proof (PtwGate.gate _ _ H (ReadZero.L 208921 119 185) (node 208920) _ ltac:(vm_compute;reflexivity) G208920) as G208921.
  pose proof (PtwGate.both _ _ H (ReadZero.L 208922 122 157) (tap_expr 1 (Tap 104515 32 (Some 0) 105 110)) (node 208921) _ _
    ltac:(vm_compute;reflexivity) F0 G208921) as G208922.
  pose proof (PtwGate.both _ _ H (ReadZero.L 208927 109 841) (node 208616) (tap_expr 1 (Tap 104515 32 (Some 4) 105 110)) _ _
    ltac:(vm_compute;reflexivity) G208616 F4) as G208927.
  pose proof (PtwGate.gate _ _ H (ReadZero.L 208936 115 27) (node 208927) _ ltac:(vm_compute;reflexivity) G208927) as G208936.
  pose proof (PtwGate.both _ _ H (ReadZero.L 208944 124 271) (node 208922) (node 208936) _ _
    ltac:(vm_compute;reflexivity) G208922 G208936) as G208944.
  pose proof (PtwGate.both _ _ H (ReadZero.L 208946 129 801) (node 208944) (tap_expr 1 (Tap 104515 32 (Some 3) 105 110)) _ _
    ltac:(vm_compute;reflexivity) G208944 F3) as G208946.
  pose proof (PtwGate.both _ _ H (ReadZero.L 224581 133 471) (node 224573) (node 208946) _ _
    ltac:(vm_compute;reflexivity) G224573 G208946) as G224581.
  pose proof (ReadRoute.bit_value _ _ _ _ G224581) as X.
  rewrite !negb_involutive in X.
  exact X.
Qed.
End PtwRefChild.
