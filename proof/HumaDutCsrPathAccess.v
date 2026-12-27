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
From Huma Require Import HumaDutBus HumaDutSlots HumaDutRetire HumaDutSlotsBank1
  HumaDutCapture HumaDutCapture1 HumaDutInput HumaDutWb HumaDutEdge.
Import Bus Capture.
From Huma Require Import HumaDutDest HumaDutSlotsBank3 HumaDutSlotsBank4
  HumaDutCapture3 HumaDutEdgeRetire HumaDutCsrIrq HumaDutLoadCore.
From Huma Require Import HumaDutLdEnable HumaDutPriority.
Import LdEnable.
From Huma Require Import HumaDutLdTrace HumaDutCommit HumaDutCsrEvent HumaDutLoadHistory
  HumaDutLoadFetch HumaDutLoadDecode HumaDutLoadAddress HumaDutNpcFetch.
Import LoadLogic.
From Huma Require Import HumaDutReadTree HumaDutReadRoute HumaDutReadZero.
From Huma Require Import HumaDutPc. Import PhysicalPc.
From Huma Require Import HumaDutLdClass HumaDutResultRd.
From Huma Require Import HumaDutRobWrite HumaDutRobMask HumaDutWritePath HumaDutChecker
 HumaDutFetchLine HumaDutRobFlags HumaDutResultPath.
From Huma Require Import HumaDutSlotsBank0 HumaDutCapture0.
From Huma Require Import HumaDutNoWrite HumaDutResult HumaDutResultCommon HumaDutResultGraph
  HumaDutLdStep HumaDutWbBase HumaDutPrf.
Import NoWrite.
From Huma Require Import HumaDutRdDecode HumaDutRdPlan HumaDutRdLookup HumaDutRdStep.
From Huma Require Import HumaDutUpper HumaDutUChain.
Import Upper.
From Huma Require Import HumaDutUData HumaDutSeqDecode HumaDutStatusBits.
From Huma Require Import HumaDutNpcNextField.
Import NpcNextField.
From Huma Require Import HumaDutUMux.
From Huma Require Import HumaDutNpcNextIndirect HumaDutUValue.
From Huma Require Import HumaDutBankRef HumaDutCsrNormalImmediate HumaDutStqWrite HumaDutCsrWrite.
Import NpcNextIndirect.
Local Open Scope Z_scope.

From Huma Require Import HumaDutCsrPathTable HumaDutCsrNormalSkip HumaDutIrqPack HumaDutIrqBits HumaDutTrapLogic.
Module CsrPathAccess.
Definition limit a:=bitSlice a 8 10.
Definition ro a:=bitSlice a 10 12=?3.
Definition debug a:=bitSlice a 4 12=?123.
Definition virtual a mode status:=(a=?384)&&(mode=?1)&&Z.testbit status 20.
Definition part o w:=tap_expr w (Tap 216475 12 (Some o) 486 294).
Section Run.
Variables d st:State.
Hypothesis H:observed d st.
Let a:=word st 216475.
Let mode:=word st 232776.
Let q:=word st 232778.
Local Notation B := (PhysicalGuard.read d st).
Lemma field o w : 0<=o -> 0<w -> o+w<=12 ->
 good d st w (part o w) (bitSlice a o (o+w)).
Proof.
 intros O W N. exact (good_tap d st H w (Tap 216475 12 (Some o) 486 294) W
  ltac:(split;[vm_compute;auto|cbn [offset size];lia])).
Qed.
Lemma eq k p n e w y z :
 row_at cells p n=Some (eqn k (test e (RV.lit w z))) ->
 good d st w e y -> 0<=z<2^w -> B k (y=?z).
Proof.
 intros T [X R] Z0. apply (compute _ _ H _ _ _ _ _ _ T).
 unfold ev,test,RV.resize,RV.cast. cbn [evalExpr sfbits]. fold (ev d st). rewrite R.
 change (ev d st (RV.resize 1 (RV.lit 1 (Z.b2z (y mod 2^w =? z mod 2^w))))=value 1 (Z.b2z (y=?z))).
 rewrite (Z.mod_small _ _ X),(Z.mod_small _ _ Z0). destruct (y=?z);reflexivity.
Qed.
Lemma bits :
 B 216486 (mode <? limit a) /\ B 216521 (ro a) /\ B 216585 (debug a) /\ B 216570 (virtual a mode q).
Proof.
 assert (M:good d st 2 (node 232776) mode)
   by exact (PhysicalPc.get d st H 232776 2 846 810 ltac:(vm_compute;auto)).
 repeat apply conj.
 - apply (compute _ _ H 216486 1 491 123 (VExprBinOp VBinLt (node 232776) (part 8 2)) _
    ltac:(vm_compute;reflexivity)).
   destruct (field 8 2 ltac:(lia) ltac:(lia) ltac:(lia)) as [V Q]. destruct M as [X Y].
   unfold ev,RV.resize,RV.cast. cbn [evalExpr sfbits]. fold (ev d st). rewrite Q,Y.
   change (0<=mode<4) in X. change (0<=limit a<4) in V.
   change (8+2) with 10. fold (limit a).
   assert (mode=0 \/ mode=1 \/ mode=2 \/ mode=3) as [->|[->|[->| ->]]] by lia;
   assert (limit a=0 \/ limit a=1 \/ limit a=2 \/ limit a=3) as [->|[->|[->| ->]]] by lia;reflexivity.
 - exact (eq 216521 491 124 (part 10 2) 2 _ 3 ltac:(vm_compute;reflexivity)
    (field 10 2 ltac:(lia) ltac:(lia) ltac:(lia)) ltac:(lia)).
 - exact (eq 216585 491 126 (part 4 8) 8 _ 123 ltac:(vm_compute;reflexivity)
    (field 4 8 ltac:(lia) ltac:(lia) ltac:(lia)) ltac:(lia)).
 - assert (A:good d st 12 (node 216475) a) by
    exact (PhysicalPc.get _ _ H 216475 12 486 294 ltac:(vm_compute;auto)).
   pose proof (eq 216555 491 125 (node 216475) 12 a 384 ltac:(vm_compute;reflexivity) A ltac:(lia)) as X.
   pose proof (eq 208616 11 67 (node 232776) 2 mode 1 ltac:(vm_compute;reflexivity) M ltac:(lia)) as Y.
   pose proof (gate_and d st H 216562 500 215 216555 208616 _ _ ltac:(vm_compute;reflexivity) X Y) as R.
   exact (TrapLogic.band d st H 216570 501 315 (node 216562) (IrqPack.single 232778 32 846 812 20)
    _ _ ltac:(vm_compute;reflexivity) R
    (IrqPack.one d st H 232778 32 846 812 20 ltac:(vm_compute;auto) ltac:(lia) ltac:(lia))).
Qed.
Lemma nonzero :
 B 90726 (negb (word st 210259=?0)) /\ B 216525 (negb (word st 210259=?0)).
Proof.
 destruct (PhysicalPc.get d st H 210259 5 427 708 ltac:(vm_compute;auto)) as [U V].
 assert (X:B 216510 (word st 210259=?0)).
 { apply (compute _ _ H 216510 1 431 488 (VExprUniOp VUniNot (node 210259)) _ ltac:(vm_compute;reflexivity)).
   unfold ev,node,RV.resize,RV.cast. cbn [evalExpr sfbits]. unfold rd in V. rewrite V.
   change (ev d st (RV.resize 1 (RV.lit 1 (Z.b2z (word st 210259 mod 2^5=?0))))=value 1 (Z.b2z (word st 210259=?0))).
   rewrite (Z.mod_small _ _ U). destruct (word st 210259=?0);reflexivity. }
 split;[|exact (gate_neg _ _ H 216525 433 652 216510 _ ltac:(vm_compute;reflexivity) X)].
 apply (compute _ _ H 90726 1 431 456 (VExprUniOp VUniOr (node 210259)) _ ltac:(vm_compute;reflexivity)).
 unfold ev,node,RV.resize,RV.cast. cbn [evalExpr sfbits]. unfold rd in V. rewrite V.
 change (ev d st (RV.resize 1 (RV.lit 1 (Z.b2z (negb (word st 210259 mod 2^5=?0)))))=value 1 (Z.b2z (negb (word st 210259=?0)))).
 rewrite (Z.mod_small _ _ U). destruct (word st 210259=?0);reflexivity.
Qed.
End Run.
End CsrPathAccess.
