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
From Huma Require Import HumaDutStqFastMask HumaDutStqFastStrobe HumaDutStqFastShift.
Module StqFastAlign.
Lemma aligns d st t p : observed d st -> routed d st -> valid t -> verified t p ->
 rd d st (id (shifted p)) = value 32
   (HumaStore.aligned_data (sizecode st t) (addr st t mod 4) (Stq.data st t)).
Proof.
 intros H U V P.
 destruct (StqFastMask.decode _ _ H U _ _ V P) as (C & X & Y & Z & _).
 destruct P as (_ & _ & _ & A & F & _ & I & _ & D & _).
 destruct (U _ _ _ I) as [u R].
 pose proof (StqFastShift.shift_value _ _ H _ _ 8 V ltac:(lia) A) as B.
 pose proof (StqFastShift.shift_value _ _ H _ _ 16 V ltac:(lia) F) as G.
 assert (T:proper 32 (Stq.field (entry t) 55)) by
   (split;[exact (proj1 V)|change (0<=55 /\ 55+32<=166 /\ 166<2^32);lia]).
 destruct (good_tap _ _ H 32 _ ltac:(lia) T) as [N E].
 fold (Stq.data st t) in E,N. fold (sl (entry t) 55 32) in E.
 apply (Frame.compute _ _ H _ _ _ _ _ _ D).
 apply Pack.resize_same;[lia| |].
 { unfold HumaStore.aligned_data. repeat destruct (_ =? _);try assumption;try lia;
   apply Z.mod_pos_bound;lia. }
 unfold PhysicalGuard.read in X,Y,Z. unfold rd in B,G,R.
 unfold ev in E. unfold ev,sel3,Stq.ref,join,node,RV.cast. cbn [evalExpr sfbits].
 rewrite X,Y,Z,R,B,G,E. destruct C as [->|[->|[->| ->]]];reflexivity.
Qed.
End StqFastAlign.
