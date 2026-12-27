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
Module Dest.
Definition row i := nth i [57950;57966;57983;57999;58015;58031;58047;58063] 0.
Definition dest st i := bitSlice (word st (row i)) 108 114.
Definition write st i :=
  let r := dest st i in
  (bitSlice (word st 183667) (Z.of_nat i) (Z.of_nat i+1) =? 1)
    && negb (r =? 0) && (r <? 32).
Definition tag i := Tap (row i) 147 (Some 108) 217 (42+i).
Definition live i := Tap 183667 8 (Some (Z.of_nat i)) 309 303.
Definition data i := nth i rd_addr_in (Tap 0 0 None 0 0).
Definition en i := nth i wen_in (Tap 0 0 None 0 0).
Definition id i := nth i [173781;173794;173807;173819;173831;173844;173857;173868] 0.
Definition pg i := nth i [218;218;219;219;219;220;220;221]%nat 0%nat.
Definition ix i := nth i [382;783;167;572;979;402;813;250]%nat 0%nat.
Definition gate w x := VExprCond (node 2) x (RV.lit w 0).
Definition conjunction e f := VExprBinOp VBinLAnd e (node f).
Definition cert i :=
  let a := id i in let t := tag i in
  proper 6 t /\ proper 5 t /\ proper 1 (live i) /\
  row_at cells (pg i) (ix i) = Some (assignment a 1 (VExprUniOp VUniOr (tap_expr 6 t))) /\
  row_at cells (pg i) (S (ix i)) = Some (assignment (a+2) 1 (VExprBinOp VBinLt (tap_expr 6 t) (RV.lit 6 32))) /\
  row_at cells 316 (58+i) = Some (assignment (a+1) 1 (conjunction (tap_expr 1 (live i)) a)) /\
  row_at cells 322 (756+i) = Some (assignment (a+3) 1 (conjunction (node (a+1)) (a+2))) /\
  row_at cells (page (data i)) (index (data i)) = Some (assignment (key (data i)) 5 (gate 5 (tap_expr 5 t))) /\
  row_at cells (page (en i)) (index (en i)) = Some (assignment (key (en i)) 1 (gate 1 (node (a+3)))).
Section Run.
Variables d st : State.
Hypothesis H : observed d st.
Local Notation R := (rd d st).
Lemma gate_ok t w e x : 0 < w -> R 2 = value 1 1 ->
  row_at cells (page t) (index t) = Some (assignment (key t) w (gate w e)) ->
  good d st w e x -> word st (key t) = x.
Proof.
  intros W N A [B V]. pose proof (proj1 (lookup _ _ H _ _ _ A)) as D.
  assert (K : R (key t) = value w x).
  { apply (compute _ _ H _ _ _ _ _ _ A). apply resize_same; [assumption|assumption|].
    unfold gate,node,ev. cbn [evalExpr]. unfold rd in N. unfold ev in V. now rewrite N,V. }
  change (NS.declared d (key t)) in D. rewrite (read_eq _ _ _ D) in K. unfold word. now rewrite K.
Qed.
Lemma combine p n k e f x y :
  row_at cells p n = Some (assignment k 1 (conjunction e f)) ->
  ev d st e = value 1 (Z.b2z x) -> R f = value 1 (Z.b2z y) ->
  R k = value 1 (Z.b2z (x && y)).
Proof.
  intros T X Y. apply (compute _ _ H _ _ _ _ _ _ T).
  unfold ev,RV.resize,RV.cast,conjunction,node. cbn [evalExpr].
  unfold ev in X. unfold rd in Y. rewrite X,Y. destruct x,y;reflexivity.
Qed.
Lemma decoded i : cert i -> R 2 = value 1 1 ->
  word st (key (data i)) = bitSlice (word st (row i)) 108 113 /\
  word st (key (en i)) = Z.b2z (write st i).
Proof.
  intros (T & A & V & NZ & LT & U & K & D & B) N. split.
  - exact (gate_ok _ 5 _ _ ltac:(lia) N D (good_tap _ _ H 5 _ ltac:(lia) A)).
  - destruct (good_tap _ _ H 6 _ ltac:(lia) T) as [X E].
    change (0<=dest st i<64) in X.
    change (ev d st (tap_expr 6 (tag i)) = value 6 (dest st i)) in E.
    assert (F : R (id i) = value 1 (Z.b2z (negb (dest st i =? 0))) /\
                R (id i + 2) = value 1 (Z.b2z (dest st i <? 32))).
    { split; [apply (compute _ _ H _ _ _ _ _ _ NZ)|apply (compute _ _ H _ _ _ _ _ _ LT)];
      unfold ev,RV.resize,RV.cast in *; cbn [evalExpr]; rewrite E;
      replace (dest st i) with (Z.of_nat (Z.to_nat (dest st i))) by lia;
      assert (Y : (Z.to_nat (dest st i)<64)%nat) by lia;
      revert Y; generalize (Z.to_nat (dest st i));intro j;
      do 64 (destruct j; [intros;reflexivity|]);lia. }
    destruct (good_tap _ _ H 1 _ ltac:(lia) V) as [M J].
    set (z:=pick st 1 (live i)) in *.
    assert (Z : z = Z.b2z (z =? 1)).
    { change (0<=z<2) in M. assert (z=0 \/ z=1) as [-> | ->] by lia;reflexivity. }
    rewrite Z in J.
    pose proof (combine _ _ _ _ _ _ _ U J (proj1 F)) as P.
    pose proof (combine _ _ _ _ _ _ _ K P (proj2 F)) as Q.
    apply (gate_ok _ 1 _ _ ltac:(lia) N B).
    split; [destruct (write st i);cbn;lia|exact Q].
Qed.
End Run.
End Dest.
