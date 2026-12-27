From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect HumaDutBus
  HumaDutInput HumaDutSlots HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2
  HumaDutSlotsBank3 HumaDutSlotsBank4 HumaDutRetire HumaDutWbBase.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge HumaDutReadZero HumaDutPrfBank HumaDutPrfPort HumaDutDest.
From Huma Require Import HumaDutPrf HumaDutReadBank HumaDutEdgeRetire HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutPrfEdge HumaDutPrfUpdate HumaDutPrfHistory HumaDutPrfWriter HumaDutReadRoute.
Import PrfEdge.
From Huma Require Import HumaDutArb.
Import Arb.
From Huma Require Import HumaDutArbSources HumaDutArbLatch HumaDutArbKill HumaDutArbVectors HumaDutArbBus.
Import ArbSources.
From Huma Require Import HumaDutExLoadMux.
Import ExLoadMux.
From Huma Require Import HumaDutExLoadPort HumaStore.
Module ExLoadWidth.
Import ExLoadPort.
Record report := Report { observed_entry : port; byte : link; half : link; fill : link; bytes : link }.
Definition field k o := ReadZero.t k 185 o.
Definition sl k o w := tap_expr w (field k o).
Definition either a b f :=
  let bits := join 2 1 (op a) (op b) in
  VExprCond (VExprBinOp VBinBAnd bits (VExprBinOp VBinSub bits (RV.lit 2 1))) (op f)
    (VExprCond (VExprPriSelectConstRange bits (RV.num 1) (RV.num 1)) (RV.lit 4 1)
      (VExprCond (VExprPriSelectConstRange bits (RV.num 0) (RV.num 0)) (RV.lit 4 2) (RV.lit 4 4))).
Definition entry t := outer (observed_entry t).
Definition valid t :=
  atwidth (entry t) 185 /\
  drives (byte t) 1 (VExprUniOp VUniNot (sl (entry t) 135 2)) /\
  drives (half t) 1 (VExprBinOp VBinEq (sl (entry t) 135 2) (RV.lit 2 1)) /\
  filler (fill t) /\ drives (bytes t) 4 (either (byte t) (half t) (fill t)).
Definition sizecode st t := pick st 2 (field (entry t) 135).
Definition width st t := bitSlice (word st (id (bytes t))) 0 3 * 8.
Definition paddr st t := pick st 32 (field (entry t) 70).
Definition vaddr st t := pick st 32 (field (entry t) 103).
Section Run.
Variables d st : State.
Hypothesis H : observed d st.
Hypothesis U : routed d st.
Local Notation B := (PhysicalGuard.read d st).
Lemma width_path t : valid t -> width st t = HumaStore.width (sizecode st t).
Proof.
  intros (T & A & B0 & I & C).
  assert (P : proper 2 (field (entry t) 135)) by (split;[exact T|vm_compute;repeat constructor;discriminate]).
  destruct (good_tap _ _ H 2 _ ltac:(lia) P) as [N E].
  fold (sizecode st t) in N,E. fold (sl (entry t) 135 2) in E.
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
    unfold ev,RV.resize,RV.cast,either,op,join,node,RV.cast. cbn [evalExpr sfbits].
    rewrite X,Y,R. destruct Cases as [-> | [-> | [-> | ->]]];reflexivity. }
  change (bitSlice (word st (id (bytes t))) 0 3 * 8 = HumaStore.width (sizecode st t)).
  rewrite (ExLoadMux.write _ _ H _ _ _ (width_of _ _ _ C) Z). destruct Cases as [-> | [-> | [-> | ->]]];reflexivity.
Qed.
End Run.
End ExLoadWidth.
