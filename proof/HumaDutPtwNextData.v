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
Module PtwData.
Definition p st := word st 271555.
Definition aux st (store:bool) := if store then negb (Z.testbit (p st) 2)
  else negb (Z.testbit (p st) 1) && negb (mxr st && Z.testbit (p st) 3).
Definition field n := tap_expr 1 (Tap 271555 8 (Some n) 874 303).
Definition sum_field := tap_expr 1 (Tap 235490 32 (Some 18) 848 849).
Definition mxr_field := tap_expr 1 (Tap 235490 32 (Some 19) 848 849).
Definition input_op (store:bool) := if store then node 93958 else node 92145.
Section Logic.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation B := (PhysicalGuard.read d st).
Local Notation E a b := (ev d st a=value 1 (Z.b2z b)).
Lemma perm i : 0<=i<8 -> E (field i) (Z.testbit (p st) i).
Proof. intro I. exact (one _ _ H 271555 8 874 303 _ ltac:(vm_compute;auto) I ltac:(lia)). Qed.
Lemma common :
  B 93960 (negb (Z.testbit (p st) 4)) /\ B 93965 (negb (sum st)) /\
  B 93968 (negb (Z.testbit (p st) 6)) /\ B 93970 (negb (Z.testbit (p st) 7)).
Proof.
  split;[exact (invert _ _ H 93960 11 214 (field 4) _ ltac:(vm_compute;reflexivity) (perm 4 ltac:(lia)))|].
  split;[exact (invert _ _ H 93965 8 904 sum_field _ ltac:(vm_compute;reflexivity)
    (one _ _ H 235490 32 848 849 18 ltac:(vm_compute;auto) ltac:(lia) ltac:(lia)))|].
  split;[exact (invert _ _ H 93968 11 215 (field 6) _ ltac:(vm_compute;reflexivity) (perm 6 ltac:(lia)))|].
  exact (invert _ _ H 93970 11 216 (field 7) _ ltac:(vm_compute;reflexivity) (perm 7 ltac:(lia))).
Qed.
Lemma initial_denial store : E (input_op store) (aux st store).
Proof.
  destruct store.
  - exact (invert _ _ H 93958 11 213 (field 2) _ ltac:(vm_compute;reflexivity) (perm 2 ltac:(lia))).
  - pose proof (invert _ _ H 93955 11 211 (field 1) _ ltac:(vm_compute;reflexivity) (perm 1 ltac:(lia))) as R.
    pose proof (land _ _ H 93956 11 212 mxr_field (field 3) _ _ ltac:(vm_compute;reflexivity)
      (one _ _ H 235490 32 848 849 19 ltac:(vm_compute;auto) ltac:(lia) ltac:(lia)) (perm 3 ltac:(lia))) as M.
    pose proof (invert _ _ H 93957 42 358 (node 93956) _ ltac:(vm_compute;reflexivity) M) as X.
    exact (land _ _ H 92145 94 953 (node 93955) (node 93957) _ _ ltac:(vm_compute;reflexivity) R X).
Qed.
End Logic.
Record lane := Lane { us:link; user_fail:link; denied0:link; sup:link; sup_u:link;
  sup_fail:link; denied1:link; denied2:link; dirty:link; allow:link; fail:link; fault:link }.
Definition and2 a b : RV.expr := VExprBinOp VBinLAnd a b.
Definition or2 a b : RV.expr := VExprBinOp VBinLOr a b.
Definition inv a : RV.expr := VExprUniOp VUniNot a.
Definition last (store:bool) l := if store then dirty l else denied2 l.
Definition route store l :=
  drives (us l) 1 (inv (node 93916)) /\
  drives (user_fail l) 1 (and2 (op (us l)) (node 93960)) /\
  drives (denied0 l) 1 (or2 (input_op store) (op (user_fail l))) /\
  drives (sup l) 1 (VExprBinOp VBinEq (node 93916) (RV.lit 2 1)) /\
  drives (sup_u l) 1 (and2 (op (sup l)) (field 4)) /\
  drives (sup_fail l) 1 (and2 (op (sup_u l)) (node 93965)) /\
  drives (denied1 l) 1 (or2 (op (denied0 l)) (op (sup_fail l))) /\
  drives (denied2 l) 1 (or2 (op (denied1 l)) (node 93968)) /\
  (if store then drives (dirty l) 1 (or2 (op (denied2 l)) (node 93970)) else True) /\
  drives (allow l) 1 (inv (op (last store l))) /\
  drives (fail l) 1 (inv (op (allow l))) /\
  drives (fault l) 1 (or2 (node 271550) (op (fail l))).
Definition access (store:bool) := if store then PA.StoreData else PA.LoadData.
Lemma test d st store l mode :
  observed d st -> route store l -> effective st false=PA.mode_code mode ->
  flag st (id (fault l))=denied st false (access store) mode.
Proof.
  intros H (A & B & C & D & F & G & I & J & K & T & U & V) P.
  destruct (common _ _ H) as (NU & NS & NA & ND).
  assert (R:located 8 903 93916 2) by (vm_compute;auto).
  pose proof (zero _ _ H _ _ _ _ _ _ A R) as Z0.
  pose proof (land _ _ H _ _ _ _ _ _ _ B Z0 NU) as Y.
  pose proof (lor _ _ H _ _ _ _ _ _ _ C (initial_denial _ _ H store) Y) as X.
  pose proof (equal _ _ H _ _ _ 2 (node 93916) (RV.lit 2 1) _ 1 D
    (PhysicalPc.get _ _ H _ _ _ _ R) ltac:(split;[lia|reflexivity])) as E.
  pose proof (land _ _ H _ _ _ _ _ _ _ F E (perm _ _ H 4 ltac:(lia))) as SU.
  pose proof (land _ _ H _ _ _ _ _ _ _ G SU NS) as S0.
  pose proof (lor _ _ H _ _ _ _ _ _ _ I X S0) as X1.
  pose proof (lor _ _ H _ _ _ _ _ _ _ J X1 NA) as X2.
  pose proof (tap_bit _ _ H 271550 874 298 ltac:(vm_compute;auto)) as Fail.
  unfold denied,allowed,PA.permitted. change (saved st false Perm) with (p st).
  change (saved st false Fault =? 1) with (flag st 271550).
  rewrite <- (privilege _ _ H) in P.
  destruct store.
  - pose proof (lor _ _ H _ _ _ _ _ _ _ K X2 ND) as X3.
    pose proof (invert _ _ H _ _ _ _ _ T X3) as AL.
    pose proof (invert _ _ H _ _ _ _ _ U AL) as FL.
    rewrite (ReadRoute.bit_value _ _ _ _ (lor _ _ H _ _ _ _ _ _ _ V Fail FL)),P.
    unfold aux. destruct mode;cbn [access PA.mode_code Z.eqb Pos.eqb];btauto.
  - pose proof (invert _ _ H _ _ _ _ _ T X2) as AL.
    pose proof (invert _ _ H _ _ _ _ _ U AL) as FL.
    rewrite (ReadRoute.bit_value _ _ _ _ (lor _ _ H _ _ _ _ _ _ _ V Fail FL)),P.
    unfold aux,mxr. destruct mode;cbn [access PA.mode_code Z.eqb Pos.eqb];btauto.
Qed.
End PtwData.
