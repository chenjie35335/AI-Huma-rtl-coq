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
Local Open Scope Z_scope.
From Huma Require Import HumaDutExDivZero HumaDutExDivShape.
From Huma Require Import HumaDutResetZero.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutBus.
From Huma Require Import HumaDutResetEval HumaDutResetRows HumaDutInitialBoot HumaDutEdge HumaDutExDivTrace HumaDutLoadCore.
From Huma Require Import HumaDutPc HumaDutResetPropagate HumaDutExAluTree HumaDutReadZero HumaDutExMulMask HumaDutSelect HumaDutPack HumaDutExAluLogic HumaDutExMulWinner HumaDutExAluAdd HumaDutStatusBits.
Module StqFastTypeQBHeldPair.
Import Frame NativeStore Bus ExDivZero Unique ResetZero ReadZero LoadLogic.

Import ExAluLogic ExAluTree ExMulMask.
Record group := Group {
 ctl:link; operand:link;
 a0:link; a1:link; a2:link; a3:link; a4:link; a5:link; a6:link; result:link;
 b0:link; b1:link; upper:link;
 u0:link;u1:link;u2:link;u3:link;u4:link }.
Definition inp u:=input_at (id u) (page u) (idx u).
Definition cond p i l w a b:=drives l w (VExprCond (test (ctl p) i) a b).
Definition low p := ReadZero.t (operand p) 32 0.
Definition wired p :=
 proper 1 (ct (ctl p) 0) /\ proper 1 (ct (ctl p) 4) /\ proper 1 (ct (ctl p) 15) /\
 proper 16 (low p) /\ atwidth (operand p) 32 /\ atwidth (a0 p) 16 /\ atwidth (a2 p) 16 /\
 atwidth (a4 p) 16 /\ atwidth (a5 p) 16 /\ atwidth (a6 p) 16 /\ atwidth (result p) 32 /\
 atwidth (b0 p) 16 /\ atwidth (b1 p) 16 /\ atwidth (upper p) 16 /\
 inp (u0 p) /\ inp (u1 p) /\ inp (u2 p) /\ inp (u3 p) /\ inp (u4 p) /\
 cond p 15 (a1 p) 16 (op (u0 p)) (op (a0 p)) /\
 cond p 0 (a2 p) 16 (op (a1 p)) (op (u1 p)) /\
 cond p 15 (a3 p) 16 (tap_expr 16 (low p)) (op (a2 p)) /\
 cond p 0 (a4 p) 16 (op (a3 p)) (op (u2 p)) /\
 cond p 0 (a6 p) 16 (op (a5 p)) (op (u3 p)) /\
 cond p 0 (result p) 32 (join 32 16 (op (a4 p)) (op (a6 p))) (op (operand p)) /\
 cond p 4 (b1 p) 16 (op (u4 p)) (op (b0 p)) /\
 cond p 4 (upper p) 16 (RV.lit 16 0) (op (b1 p)).
Definition answer st p :=
 if ctlbit st (ctl p) 0 then
   parts (if ctlbit st (ctl p) 15 then pick st 16 (low p) else word st (id (a0 p)))
   (word st (id (a5 p))) 16 16
 else word st (id (operand p)).
Definition high st p := if ctlbit st (ctl p) 4 then 0 else word st (id (b0 p)).
Section Circuit.
Variables d st:State.
Hypotheses (H:observed d st) (I:Bus.routed d st).
Local Notation G:=(Select.good d st).
Lemma left k t e f w z : proper 1 t -> signal st t=true ->
 drives k w (VExprCond (tap_expr 1 t) e f) -> 0<w ->
 G w e z -> (exists x,ev d st f=Sret x) -> G w (op k) z.
Proof.
 intros T N D B [R A] [x X]. pose proof (ExAluTree.bit_value _ _ H _ _ T N) as V.
 split;[exact R|]. apply (Frame.compute _ _ H _ _ _ _ _ _ D).
 apply Pack.resize_same;[lia|exact R|]. unfold ev. cbn [evalExpr]. fold (ev d st).
 rewrite V,X,A. reflexivity.
Qed.
Lemma read k w : atwidth k w -> G w (op k) (word st (id k)).
Proof. intro W. exact (PhysicalPc.get _ _ H _ _ _ _ W). Qed.
Lemma concat x y a b : G 16 x a -> G 16 y b -> G 32 (join 32 16 x y) (parts a b 16 16).
Proof.
 intros [A X] [B Y]. split;[exact (StatusBits.bound _ _ 16 16 ltac:(lia) ltac:(lia))|].
 exact (join_value _ _ 16 16 _ _ _ _ ltac:(lia) ltac:(lia) X Y).
Qed.
Lemma combine p : wired p -> word st (id (result p))=answer st p /\ word st (id (upper p))=high st p.
Proof.
 intros (T & U & V & D & W & A & B & C & F & L & M & Y & Z & R &
   I0&I1&I2&I3&I4&Q0&Q1&Q2&Q3&Q4&Q5&Q6&Q7).
 split.
 - apply (ExMulWinner.read_word _ _ H _ _ _ M).
   unfold answer,ctlbit. destruct (signal st (ct (ctl p) 0)) eqn:E.
   + refine (left _ _ _ _ _ _ T E Q5 ltac:(lia) _
      (ex_intro _ _ (proj2 (read _ _ W)))).
     apply concat.
     * refine (left _ _ _ _ _ _ T E Q3 ltac:(lia) _ (I _ _ _ I2)).
       destruct (signal st (ct (ctl p) 15)) eqn:J.
       -- exact (left _ _ _ _ _ _ V J Q2 ltac:(lia) (good_tap _ _ H 16 _ ltac:(lia) D)
            (ex_intro _ _ (proj2 (read _ _ B)))).
       -- refine (ExAluAdd.bypass _ _ H _ _ _ _ _ V J Q2
          (ex_intro _ _ (proj2 (good_tap _ _ H 16 _ ltac:(lia) D))) _).
          exact (left _ _ _ _ _ _ T E Q1 ltac:(lia)
           (ExAluAdd.bypass _ _ H _ _ _ _ _ V J Q0 (I _ _ _ I0) (read _ _ A)) (I _ _ _ I1)).
     * exact (left _ _ _ _ _ _ T E Q4 ltac:(lia) (read _ _ F) (I _ _ _ I3)).
   + exact (ExAluLogic.choose _ _ H _ _ _ _ false _ _ Q5 T E (concat _ _ _ _ (read _ _ C) (read _ _ L)) (read _ _ W)).
 - apply (ExMulWinner.read_word _ _ H _ _ _ R).
   unfold high,ctlbit. destruct (signal st (ct (ctl p) 4)) eqn:E.
   + exact (left _ _ _ _ _ _ U E Q7 ltac:(lia) (conj (A:=0<=0<2^16) ltac:(lia) eq_refl)
       (ex_intro _ _ (proj2 (read _ _ Z)))).
   + exact (ExAluAdd.bypass _ _ H _ _ _ _ _ U E Q7 (ex_intro _ (HMapBits (Build_SZ 0 16 false)) eq_refl)
       (ExAluAdd.bypass _ _ H _ _ _ _ _ U E Q6 (I _ _ _ I4) (read _ _ Y))).
Qed.
End Circuit.

End StqFastTypeQBHeldPair.
