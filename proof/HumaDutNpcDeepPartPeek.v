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
From Huma Require Import HumaDutStqTrace HumaDutStqUpdate HumaDutStqWrite LatestVisibleWrite.
Import StqUpdate StqWrite StqTrace.
From Huma Require Import HumaDutStqStaHistory HumaDutStqStaVirtualTrace.
From Huma Require Import HumaDutStqFastTypeQPulse HumaDutStqFastTypeQValid HumaDutMemReadyQueue.
From Huma Require Import HumaDutResult HumaDutResultCheck HumaDutWbRobReflect HumaDutWbRobMask HumaDutReadZero.
Module NpcDeepPartPeek.
Import StqFastTypeQPulse StqFastTypeQValid.
Local Opaque array.
Definition route i:=nth i [StqRead.Channel (Pin 282683 417 183) (Pin 95697 418 799) (Pin 95698 420 661) (Pin 95699 421 0) (Pin 362300 0 138) (Pin 95700 427 698) (Pin 362301 0 139);
 StqRead.Channel (Pin 282702 417 184) (Pin 95658 418 800) (Pin 95659 421 1) (Pin 95660 422 0) (Pin 362296 0 134) (Pin 95661 427 699) (Pin 362297 0 135);
 StqRead.Channel (Pin 282719 417 185) (Pin 95615 418 801) (Pin 95616 422 1) (Pin 95617 423 0) (Pin 362292 0 130) (Pin 95618 427 700) (Pin 362293 0 131);
 StqRead.Channel (Pin 282738 417 186) (Pin 95573 418 802) (Pin 95574 423 1) (Pin 95575 424 0) (Pin 362288 0 126) (Pin 95577 427 701) (Pin 362289 0 127)] (StqRead.Channel (Pin 282683 417 183) (Pin 95697 418 799) (Pin 95698 420 661) (Pin 95699 421 0) (Pin 362300 0 138) (Pin 95700 427 698) (Pin 362301 0 139)).
Definition slot i:=nth i [(Pin 282683 417 183);
 (Pin 282702 417 184);
 (Pin 282719 417 185);
 (Pin 282738 417 186)] ((Pin 282683 417 183)).
Definition payload_sc i:=nth i [(Pin 95701 431 433);
 (Pin 95662 431 434);
 (Pin 95619 431 435);
 (Pin 95578 431 436)] ((Pin 95701 431 433)).
Definition target st i:= word st (id (slot i)).
Definition owner st i:=grab st (payload_sc i) 38 7.
Definition comp i:= VExprUniOp VUniNeg (RV.resize 7 (join 7 6 (RV.lit 1 0) (ref (slot i)))).
Definition cert i :=
 let r:=route i in
 at_pin (slot i) 6 /\ drives (StqRead.inv r) 7 (comp i) /\
 drives (StqRead.signed_ok r) 1 (StqRead.guard r) /\
 drives (StqRead.shifted r) 166 (port (id (StqRead.inv r))) /\
 StqRead.routed_input (StqRead.missing r) /\ StqRead.routed_input (StqRead.unknown r) /\
 drives (StqRead.middle r) 166 (VExprCond (ref (StqRead.signed_ok r)) (ref (StqRead.shifted r)) (ref (StqRead.missing r))) /\
 drives (payload_sc i) 166 (VExprCond (StqRead.high r) (ref (StqRead.middle r)) (ref (StqRead.unknown r))).
Definition pin_link x:=ReadZero.L (id x) (pg x) (ix x).
Definition test (f:WbRobMask.lookup_fn) x w e :=
 match f (pg x) (ix x) with
 | Some (RV.Eqn j u false None h) => (j =? id x) && (u =? w) && ResultCheck.same h (RV.resize w e)
 | _=>false end.
Lemma accepts ps x w e : test (WbRobMask.cache ps) x w e=true -> drives x w e.
Proof.
 unfold test,drives. rewrite WbRobMask.cache_ok.
 destruct (row_at cells _ _) as [[j u [] [a|] y]|];try discriminate.
 rewrite !andb_true_iff,!Z.eqb_eq. intros [[-> ->] X]. now rewrite (ResultCheck.sound _ _ X).
Qed.
Definition pages:=[406;412;415;417;418;420;421;422;423;424;427;431]%nat.
Definition checks f i:=
 let r:=route i in
 WbRobReflect.shape_b f (pin_link (slot i)) 6 &&
 test f (StqRead.inv r) 7 (comp i) &&

 test f (StqRead.shifted r) 166 (port (id (StqRead.inv r))) &&
 test f (StqRead.middle r) 166 (VExprCond (ref (StqRead.signed_ok r)) (ref (StqRead.shifted r)) (ref (StqRead.missing r))) &&
 test f (payload_sc i) 166 (VExprCond (StqRead.high r) (ref (StqRead.middle r)) (ref (StqRead.unknown r))).
Lemma verified:forallb (checks (WbRobMask.cache pages)) (seq 0 4)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma routes b : (b<4)%nat -> cert b.
Proof.
 intro I. pose proof (proj1 (forallb_forall _ _) verified b (proj2 (in_seq 4 0 b) ltac:(lia))) as M.
 unfold checks in M. rewrite !andb_true_iff in M. destruct M as [[[[A B] D] E] F].
 apply WbRobReflect.shape_ok in A. unfold WbRobMask.shape in A. rewrite WbRobMask.cache_ok in A.
 assert (C:drives (StqRead.signed_ok (route b)) 1 (StqRead.guard (route b))).
 { do 4 (destruct b;[vm_compute;reflexivity|]);lia. }
 refine (conj A (conj (accepts _ _ _ _ B) (conj C
    (conj (accepts _ _ _ _ D) _)))).
 assert (Y: StqRead.routed_input (StqRead.missing (route b)) /\ StqRead.routed_input (StqRead.unknown (route b))).
 { do 4 (destruct b;[vm_compute;repeat constructor|]);lia. }
 exact (conj (proj1 Y) (conj (proj2 Y) (conj (accepts _ _ _ _ E) (accepts _ _ _ _ F)))).
Qed.
Section Read.
Variables d st:State.
Hypothesis H:observed d st.
Variable b:nat.
Hypothesis J0:(b<4)%nat.
Local Notation r:=(route b).
Local Notation E:=(ev d st).
Local Notation R:=(rd d st).
Lemma decode :
  let q:=target st b in
  0<=q<64 /\ E (low (id (StqRead.inv r)) 6) = value 6 (63-q) /\
  E (StqRead.high r) = value 1 1 /\ R (id (StqRead.signed_ok r)) = value 1 1.
Proof.
  intro q. destruct (routes _ J0) as (P & A & B & _).
  destruct (full _ _ H (slot b) 6 ltac:(lia) P) as [N S].
  change (0<=q<64) in N. change (ev d st (node (id (slot b))) = value 6 q) in S.
  split;[exact N|].
  assert (Q : exists i:nat, (i < 64)%nat /\ q = Z.of_nat i).
  { exists (Z.to_nat q). lia. }
  destruct Q as [i [I J]].
  assert (X : R (id (StqRead.inv r)) = value 7 (127-q)).
  { apply (compute _ _ H _ _ _ _ _ _ A).
    unfold ev,comp,ref,join,RV.resize,RV.cast in *. cbn [evalExpr sfbits].
    rewrite S,J. do 64 (destruct i;[reflexivity|]). lia. }
  unfold rd in X. split;[|split].
  - unfold ev,low,node. cbn [evalExpr]. rewrite X,J.
    do 64 (destruct i;[reflexivity|]). lia.
  - unfold ev,StqRead.high,ref,node. cbn [evalExpr]. rewrite X,J.
    do 64 (destruct i;[reflexivity|]). lia.
  - apply (compute _ _ H _ _ _ _ _ _ B).
    unfold ev,StqRead.guard,sign,ref,node,RV.resize,RV.cast. cbn [evalExpr sfbits].
    rewrite X,J. do 64 (destruct i;[reflexivity|]). lia.
Qed.
Lemma read : Bus.routed d st ->
  0<=target st b<64 /\ word st (id (payload_sc b)) = item st (target st b).
Proof.
  intro U. destruct (routes _ J0) as (_ & _ & _ & C & I & J & D & F).
  destruct decode as [Q [L [X Y]]]. split;[exact Q|].
  assert (W : 0 <= item st (target st b) < 2^166) by (apply Z.mod_pos_bound;lia).
  pose proof (compute _ _ H _ _ _ _ _ _ C (StqRead.array_shift _ _ H _ _ Q L)) as V.
  pose proof (mux_value _ _ H _ _ _ _ _ _ _ _ D ltac:(lia) W Y V (U _ _ _ I)) as R1.
  exact (result _ _ H _ _ _ _ F (mux_value _ _ H _ _ _ _ _ _ _ _ F ltac:(lia) W X R1 (U _ _ _ J))).
Qed.
End Read.
Theorem tag start env s j i : DutTrace.legal start env s j -> (i<4)%nat ->
 let st:=fst (s j) in owner st i=StqTrace.ff st (target st i) 15 7.
Proof.
 intros L I st. destruct (Stq.on_trace _ _ _ _ L) as [d [H U]].
 destruct (read _ _ H i I U) as [Q V]. fold st in Q,V.
 pose proof (MemReadyQueue.fields _ Q) as K. unfold MemReadyQueue.layout in K. rewrite !andb_true_iff in K.
 unfold owner,grab. rewrite V. exact (field_value st _ 38 15 7 7 Q (proj2 (proj1 K)) ltac:(lia) ltac:(lia)).
Qed.
End NpcDeepPartPeek.
