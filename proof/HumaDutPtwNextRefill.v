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
From Huma Require Import HumaDutArbBus HumaDutStqWrite HumaDutMatchFtqLogic HumaDutMatchDiagTrace
  HumaDutPtwNextDirect.
Import ArbBus StqWrite.
Module PtwRefill.
Definition perm := Wire 8 (Tap 271564 8 None 874 312).
Definition global := Wire 1 (Tap 271564 8 (Some 5) 874 312).
Definition asid := Wire 9 (Tap 262130 32 (Some 22) 867 320).
Definition lvl := Wire 1 (Tap 271562 1 None 874 310).
Definition vpn := Wire 20 (Tap 262132 20 None 867 322).
Definition ppn := Wire 20 (Tap 271561 20 None 874 309).
Definition early := Wire 1 (Tap 159372 1 None 133 604).
Definition status := Wire 1 (Tap 159374 1 None 119 291).
Definition state_bus := Cat (Cat global asid) (Cat lvl vpn).
Definition client := Cat state_bus (Cat (Cat lvl ppn) (Cat perm status)).
Definition latch := Cat (Cat (Wire 60 (Tap 159371 60 None 115 265)) early) client.
Definition apply_resp := Cat (Cat (Wire 60 (Tap 330097 60 None 119 290)) early) client.
Definition fill := Cat (Wire 121 (Tap 330048 121 None 193 389)) (Zero 1).
Definition first := Cat (Wire 58 (Tap 330097 60 (Some 0) 119 290))
  (Cat (Cat (Cat early global) (Cat asid lvl)) (Cat (Cat vpn lvl) (Cat ppn perm))).
Definition held := Wire 119 (Tap 330061 122 (Some 1) 198 181).
Definition final_bus := Cat (Cat (Wire 1 (Tap 329874 1 None 221 701)) (Wire 1 (Tap 330064 1 None 221 703)))
  (Cat (Wire 119 (Tap 329877 119 None 221 702)) (Wire 1 (Tap 330091 1 None 221 704))).
Definition pending := Tap 330097 60 (Some 58) 119 290.
Lemma ports : valid latch /\ valid apply_resp /\ valid fill /\ valid first /\ valid held /\
  valid final_bus /\ proper 1 pending.
Proof. vm_compute;repeat constructor;discriminate. Qed.
Definition field_at st k i := cut (word st k) i 1.
Section Logic.
Variables d st:State.
Hypotheses (H:observed d st) (U:routed d st).
Local Notation B := (PhysicalGuard.read d st).
Local Notation E a b := (ev d st a = value 1 (Z.b2z b)).
Lemma through k p n e t f b i :
  row_at cells p n = Some (assignment k (width t) (VExprCond e (expr t) (expr f))) ->
  valid t -> valid f -> width f=width t -> 0<width t -> E e b ->
  field_at st k i = if b then cut (val st t) i 1 else cut (val st f) i 1.
Proof.
  intros R T F W M C. destruct (evaluate _ _ _ H T) as [A X].
  destruct (evaluate _ _ _ H F) as [D Y]. rewrite W in D,Y.
  assert (V:good d st (width t) (node k) (if b then val st t else val st f)).
  { split;[destruct b;assumption|]. apply (compute _ _ H _ _ _ _ _ _ R).
    apply Pack.resize_same;[assumption|destruct b;assumption|].
    unfold ev. cbn [evalExpr]. fold (ev d st). rewrite C,X,Y. destruct b;reflexivity. }
  unfold field_at. rewrite (MatchFtqBus.same _ _ _ _ _ V). destruct b;reflexivity.
Qed.
Lemma pass k p n c u x w j xp xn i :
  row_at cells p n = Some (assignment k w (VExprCond (node c) (node u) (node x))) ->
  0<w -> input_at u 8 j -> located xp xn x w -> B c false -> field_at st k i=field_at st x i.
Proof.
  intros T W A X C. unfold field_at.
  rewrite (MatchFtqBus.same _ _ _ _ _ (inactive _ _ H U _ _ _ _ _ _ _ _ _ T W A C
    (PhysicalPc.get _ _ H _ _ _ _ X))). reflexivity.
Qed.
Lemma guard k p n a cp cn t f fp fn i :
  row_at cells p n = Some (assignment k (width t) (VExprCond (node a) (expr t) (node f))) ->
  located cp cn a 1 -> valid t -> 0<width t -> located fp fn f (width t) ->
  field_at st k i = if flag st a then cut (val st t) i 1 else field_at st f i.
Proof.
  intros R A T W F. unfold field_at.
  rewrite (MatchFtqBus.same _ _ _ _ _ (LoadLogic.mux _ _ H _ _ _ _ _ (expr t) (node f) _ _ _
    R W (tap_bit _ _ H _ _ _ A) (evaluate _ _ _ H T) (PhysicalPc.get _ _ H _ _ _ _ F))).
  destruct (flag st a);reflexivity.
Qed.
End Logic.
End PtwRefill.
