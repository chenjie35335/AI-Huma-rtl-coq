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
From Huma Require Import HumaDutLoadCore HumaDutInput HumaDutEdge HumaDutCapture
  HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2 HumaDutSlotsBank3
  HumaDutSlotsBank4 HumaDutCapture2 HumaStore.
Import Capture.
From Huma Require Import HumaDutStq HumaDutStqLanes HumaDutStqPack HumaDutStqArray.
Import Stq StqPack StqArray.
From Huma Require Import HumaDutStqRead HumaDutStqPorts0 HumaDutStqPorts1.
From Huma Require Import HumaDutStqFastPins.
Import StqFastPins.
Module StqFastMask.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Hypothesis U:routed d st.
Local Notation B := (PhysicalGuard.read d st).
Definition decoded t p :=
 let f:=sizecode st t in
 (f=0 \/ f=1 \/ f=2 \/ f=3) /\
 B (id (byte t)) (f =? 0) /\ B (id (half t)) (f =? 1) /\ B (id (isword p)) (f =? 2) /\
 rd d st (id (bytes t)) = value 4 (if f =? 0 then 1 else if f =? 1 then 2 else 4).
Lemma decode t p : valid t -> verified t p -> decoded t p.
Proof.
  intros [T [_ [_ [_ [_ [_ [_ [_ [A [B0 [I C]]]]]]]]]]].
  assert (P : proper 2 (field (entry t) 52)) by (split;[exact T|vm_compute;repeat constructor;discriminate]).
  destruct (good_tap _ _ H 2 _ ltac:(lia) P) as [N E].
  fold (sizecode st t) in N,E. fold (sl (entry t) 52 2) in E.
  change (0 <= sizecode st t < 4) in N.
  assert (Cases : sizecode st t = 0 \/ sizecode st t = 1 \/ sizecode st t = 2 \/ sizecode st t = 3) by lia.
  assert (X : B (id (byte t)) (sizecode st t =? 0)).
  { apply (compute _ _ H _ _ _ _ _ _ A). unfold ev,RV.resize,RV.cast in *.
    cbn [evalExpr sfbits]. rewrite E. destruct Cases as [-> | [-> | [-> | ->]]];reflexivity. }
  assert (Y : B (id (half t)) (sizecode st t =? 1)).
  { apply (compute _ _ H _ _ _ _ _ _ B0). unfold ev,RV.resize,RV.cast in *.
    cbn [evalExpr sfbits]. rewrite E. destruct Cases as [-> | [-> | [-> | ->]]];reflexivity. }
  destruct (U _ _ _ I) as [u R].
  assert (Z : rd d st (id (bytes t)) = value 4
    (if sizecode st t =? 0 then 1 else if sizecode st t =? 1 then 2 else 4)).
  { apply (compute _ _ H _ _ _ _ _ _ C).
    unfold PhysicalGuard.read in X,Y. unfold rd in R.
    unfold ev,RV.resize,RV.cast,either,ref,join,node,RV.cast. cbn [evalExpr sfbits].
    rewrite X,Y,R. destruct Cases as [-> | [-> | [-> | ->]]];reflexivity. }
  intros [W _]. refine (conj Cases (conj X (conj Y (conj _ Z)))).
  apply (Frame.compute _ _ H _ _ _ _ _ _ W). unfold ev,RV.resize,RV.cast in *.
  cbn [evalExpr sfbits]. rewrite E. destruct Cases as [-> | [-> | [-> | ->]]];reflexivity.
Qed.
Lemma mask t p : valid t -> verified t p ->
 rd d st (id (masked p)) = value 32 (HumaStore.mask (HumaStore.width (sizecode st t))).
Proof.
 intros V P. destruct (decode _ _ V P) as (C & _ & _ & _ & E).
 destruct P as (_ & _ & _ & _ & _ & _ & _ & _ & _ & X & Y & Z & A & F & G).
 set (w:=HumaStore.width (sizecode st t)).
 assert (M:forall l n, Stq.drives l 1 (cmp t n) -> (n=8 \/ n=16 \/ n=32) ->
   rd d st (id l) = value 1 (Z.b2z (w =? n))).
 { intros l n D K. apply (Frame.compute _ _ H _ _ _ _ _ _ D).
   unfold ev,RV.resize,cmp,join,low,node,w,RV.cast. cbn [evalExpr sfbits]. unfold rd in E.
   rewrite E. destruct K as [->|[->| ->]],C as [->|[->|[->| ->]]];reflexivity. }
 pose proof (M _ _ X ltac:(auto)) as R8. pose proof (M _ _ Y ltac:(auto)) as R16.
 pose proof (M _ _ Z ltac:(auto)) as R32.
 assert (K:rd d st (id (mW p)) = value 32 (if w=?32 then 4294967295 else 0)).
 { apply (Frame.compute _ _ H _ _ _ _ _ _ A).
   unfold ev,RV.resize,RV.cast,Stq.ref,node. cbn [evalExpr sfbits]. unfold rd in R32.
   rewrite R32. destruct (w=?32);reflexivity. }
 assert (J:rd d st (id (mH p)) = value 32 (if w=?16 then 65535 else if w=?32 then 4294967295 else 0)).
 { apply (Frame.compute _ _ H _ _ _ _ _ _ F).
   unfold ev,RV.resize,RV.cast,Stq.ref,node. cbn [evalExpr sfbits]. unfold rd in R16,K.
   rewrite R16,K. destruct (w=?16),(w=?32);reflexivity. }
 apply (Frame.compute _ _ H _ _ _ _ _ _ G).
 unfold ev,RV.resize,RV.cast,Stq.ref,node,HumaStore.mask. cbn [evalExpr sfbits]. unfold rd in R8,J.
 rewrite R8,J. destruct (w=?8),(w=?16),(w=?32);reflexivity.
Qed.
End Circuit.
End StqFastMask.
