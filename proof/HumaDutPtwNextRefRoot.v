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
Module PtwRefRoot.
Import PtwRefFault PtwAccess.
Lemma circuit d st : observed d st ->
  flag st 224536=check (word st 104445) true (word st 232776) /\
  flag st 208830=table (word st 104445).
Proof.
  intro H. destruct (modes _ _ H) as [G213928 G208616].
  pose proof (one _ _ H 104445 32 105 107 0 ltac:(vm_compute;auto) ltac:(lia) ltac:(lia)) as F0.
  pose proof (one _ _ H 104445 32 105 107 2 ltac:(vm_compute;auto) ltac:(lia) ltac:(lia)) as F2.
  pose proof (one _ _ H 104445 32 105 107 1 ltac:(vm_compute;auto) ltac:(lia) ltac:(lia)) as F1.
  pose proof (PtwGate.gate _ _ H (ReadZero.L 208755 109 830) (tap_expr 1 (Tap 104445 32 (Some 1) 105 107)) _ ltac:(vm_compute;reflexivity) F1) as G208755.
  pose proof (PtwGate.both _ _ H (ReadZero.L 208756 115 17) (tap_expr 1 (Tap 104445 32 (Some 2) 105 107)) (node 208755) _ _
    ltac:(vm_compute;reflexivity) F2 G208755) as G208756.
  pose proof (PtwGate.gate _ _ H (ReadZero.L 208757 119 181) (node 208756) _ ltac:(vm_compute;reflexivity) G208756) as G208757.
  pose proof (PtwGate.both _ _ H (ReadZero.L 208763 122 154) (tap_expr 1 (Tap 104445 32 (Some 0) 105 107)) (node 208757) _ _
    ltac:(vm_compute;reflexivity) F0 G208757) as G208763.
  pose proof (good_tap _ _ H 2 (Tap 104445 32 (Some 30) 105 107) ltac:(lia)
    ltac:(vm_compute;repeat constructor;discriminate)) as F30.
  pose proof (PtwRefFault.reduce _ _ H 208773 109 831 _ (tap_expr 2 (Tap 104445 32 (Some 30) 105 107)) _ ltac:(vm_compute;reflexivity) F30) as G208773.
  pose proof (PtwGate.gate _ _ H (ReadZero.L 208779 115 18) (node 208773) _ ltac:(vm_compute;reflexivity) G208773) as G208779.
  pose proof (PtwGate.both _ _ H (ReadZero.L 208781 124 268) (node 208763) (node 208779) _ _
    ltac:(vm_compute;reflexivity) G208763 G208779) as G208781.
  pose proof (one _ _ H 104445 32 105 107 3 ltac:(vm_compute;auto) ltac:(lia) ltac:(lia)) as F3.
  pose proof (PtwGate.either _ _ H (ReadZero.L 208790 109 832) (tap_expr 1 (Tap 104445 32 (Some 1) 105 107)) (tap_expr 1 (Tap 104445 32 (Some 3) 105 107)) _ _
    ltac:(vm_compute;reflexivity) F1 F3) as G208790.
  pose proof (PtwGate.both _ _ H (ReadZero.L 224510 129 798) (node 208781) (node 208790) _ _
    ltac:(vm_compute;reflexivity) G208781 G208790) as G224510.
  pose proof (good_tap _ _ H 10 (Tap 104445 32 (Some 10) 105 107) ltac:(lia)
    ltac:(vm_compute;repeat constructor;discriminate)) as F10.
  pose proof (PtwRefFault.reduce _ _ H 208963 109 834 _ (tap_expr 10 (Tap 104445 32 (Some 10) 105 107)) _ ltac:(vm_compute;reflexivity) F10) as G208963.
  pose proof (PtwGate.gate _ _ H (ReadZero.L 208967 115 21) (node 208963) _ ltac:(vm_compute;reflexivity) G208963) as G208967.
  pose proof (PtwGate.both _ _ H (ReadZero.L 224517 131 56) (node 224510) (node 208967) _ _
    ltac:(vm_compute;reflexivity) G224510 G208967) as G224517.
  pose proof (one _ _ H 104445 32 105 107 6 ltac:(vm_compute;auto) ltac:(lia) ltac:(lia)) as F6.
  pose proof (PtwGate.both _ _ H (ReadZero.L 224525 133 470) (node 224517) (tap_expr 1 (Tap 104445 32 (Some 6) 105 107)) _ _
    ltac:(vm_compute;reflexivity) G224517 F6) as G224525.
  pose proof (one _ _ H 104445 32 105 107 4 ltac:(vm_compute;auto) ltac:(lia) ltac:(lia)) as F4.
  pose proof (PtwGate.gate _ _ H (ReadZero.L 208969 109 835) (tap_expr 1 (Tap 104445 32 (Some 4) 105 107)) _ ltac:(vm_compute;reflexivity) F4) as G208969.
  pose proof (PtwGate.both _ _ H (ReadZero.L 208974 115 22) (node 213928) (node 208969) _ _
    ltac:(vm_compute;reflexivity) G213928 G208969) as G208974.
  pose proof (PtwGate.gate _ _ H (ReadZero.L 208981 119 183) (node 208974) _ ltac:(vm_compute;reflexivity) G208974) as G208981.
  pose proof (PtwGate.both _ _ H (ReadZero.L 208991 122 155) (tap_expr 1 (Tap 104445 32 (Some 0) 105 107)) (node 208981) _ _
    ltac:(vm_compute;reflexivity) F0 G208981) as G208991.
  pose proof (PtwGate.both _ _ H (ReadZero.L 208993 109 836) (node 208616) (tap_expr 1 (Tap 104445 32 (Some 4) 105 107)) _ _
    ltac:(vm_compute;reflexivity) G208616 F4) as G208993.
  pose proof (PtwGate.gate _ _ H (ReadZero.L 208994 115 23) (node 208993) _ ltac:(vm_compute;reflexivity) G208993) as G208994.
  pose proof (PtwGate.both _ _ H (ReadZero.L 208995 124 269) (node 208991) (node 208994) _ _
    ltac:(vm_compute;reflexivity) G208991 G208994) as G208995.
  pose proof (PtwGate.both _ _ H (ReadZero.L 209010 129 799) (node 208995) (tap_expr 1 (Tap 104445 32 (Some 3) 105 107)) _ _
    ltac:(vm_compute;reflexivity) G208995 F3) as G209010.
  pose proof (PtwGate.both _ _ H (ReadZero.L 224536 156 157) (node 224525) (node 209010) _ _
    ltac:(vm_compute;reflexivity) G224525 G209010) as G224536.
  pose proof (PtwGate.gate _ _ H (ReadZero.L 208807 115 19) (node 208790) _ ltac:(vm_compute;reflexivity) G208790) as G208807.
  pose proof (PtwGate.both _ _ H (ReadZero.L 208816 129 797) (node 208781) (node 208807) _ _
    ltac:(vm_compute;reflexivity) G208781 G208807) as G208816.
  pose proof (PtwGate.either _ _ H (ReadZero.L 208824 109 833) (tap_expr 1 (Tap 104445 32 (Some 4) 105 107)) (tap_expr 1 (Tap 104445 32 (Some 6) 105 107)) _ _
    ltac:(vm_compute;reflexivity) F4 F6) as G208824.
  pose proof (one _ _ H 104445 32 105 107 7 ltac:(vm_compute;auto) ltac:(lia) ltac:(lia)) as F7.
  pose proof (PtwGate.either _ _ H (ReadZero.L 208826 115 20) (node 208824) (tap_expr 1 (Tap 104445 32 (Some 7) 105 107)) _ _
    ltac:(vm_compute;reflexivity) G208824 F7) as G208826.
  pose proof (PtwGate.gate _ _ H (ReadZero.L 208827 119 182) (node 208826) _ ltac:(vm_compute;reflexivity) G208826) as G208827.
  pose proof (PtwGate.both _ _ H (ReadZero.L 208830 131 55) (node 208816) (node 208827) _ _
    ltac:(vm_compute;reflexivity) G208816 G208827) as G208830.
  pose proof (ReadRoute.bit_value _ _ _ _ G224536) as X.
  rewrite !negb_involutive in X.
  split;[exact X|].
  pose proof (ReadRoute.bit_value _ _ _ _ G208830) as Y. rewrite !negb_involutive in Y.
  rewrite <- pointer. exact Y.
Qed.
End PtwRefRoot.
