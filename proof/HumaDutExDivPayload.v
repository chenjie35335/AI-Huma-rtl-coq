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
From Huma Require Import HumaDutReadRoute HumaDutArbKill HumaDivControl.
From Huma Require Import HumaDutExDiv HumaDiv HumaDutArbBus.
From Huma Require Import HumaDivStep HumaDutExDivSign HumaDutStqWrite.
From Huma Require Import HumaDutExDivStep.
From Huma Require Import HumaDutExDivClock.
From Huma Require Import HumaDutExDivLoad.
From Huma Require Import HumaDutExDivTag.
Module ExDivPayload.
Import ExDiv ExDivSign ExDivStep ExDivClock ExDivLoad ExDivTag.
Record ff := FF { choice:link; feed:link }.
Record regs := Regs { rem_sel:ff; rem_neg:ff; quo_neg:ff; word_op:ff; dvs_in:link }.
Definition latches c f l e := atwidth l 1 /\
 drives (choice f) 1 (VExprCond (op (accept c)) e (op l)) /\
 drives (feed f) 1 (keep 1 (op (choice f))) /\ saves l 1 (feed f).
Definition valid c p k i f :=
 atwidth (accept c) 1 /\ atwidth (divisor p) 32 /\ atwidth (r p) 32 /\ atwidth (q p) 32 /\
 latches c (rem_sel f) (is_rem p) (cut (func i) 3 1 1) /\
 latches c (rem_neg f) (nr p) (op (negative (left i))) /\
 latches c (quo_neg f) (nq p) (op (neg_quo i)) /\
 latches c (word_op f) (is_half p) (op (halfop i)) /\
 drives (x0 k) 32 (VExprCond (op (accept c)) (RV.lit 32 0) (op (r p))) /\
 drives (q0 k) 32 (VExprCond (op (accept c)) (op (mag (left i))) (op (q p))) /\
 drives (y0 k) 32 (VExprCond (op (accept c)) (op (mag (right i))) (op (divisor p))) /\
 drives (dvs_in f) 32 (keep 32 (op (y0 k))) /\ saves (divisor p) 32 (dvs_in f).
Definition regs0 := Regs
 (FF (L 56861 325 132) (L 323969 329 400))
 (FF (L 56866 325 135) (L 323966 329 403))
 (FF (L 56864 325 133) (L 323968 329 401))
 (FF (L 56865 325 134) (L 323965 329 402))
 (L 323970 329 399).
Lemma checked0 : valid lane0 path0 chain0 issue0 regs0.
Proof. vm_compute;repeat constructor;discriminate. Qed.
Definition regs1 := Regs
 (FF (L 56939 325 155) (L 323908 329 421))
 (FF (L 56945 325 158) (L 323906 329 424))
 (FF (L 56942 325 156) (L 323907 329 422))
 (FF (L 56944 325 157) (L 323905 329 423))
 (L 323909 329 420).
Lemma checked1 : valid lane1 path1 chain1 issue1 regs1.
Proof. vm_compute;repeat constructor;discriminate. Qed.
Section Circuit.
Variables d st after:State.
Hypotheses (H:observed d st) (U:DutEdge.updates d st after) (R:routed d st) (Reset:rd d st 2=value 1 1).
Lemma bit_ff c f l e b :
 atwidth (accept c) 1 -> latches c f l e -> ev d st e = value 1 (Z.b2z b) ->
 sel after l = if sel st (accept c) then b else sel st l.
Proof.
 intros A (L & D & X & S) E.
 assert (B:0<=Z.b2z b<2^1) by (destruct b;cbn;lia).
 destruct (mux d st H _ _ _ 1 _ _ _ _ _ _ D ltac:(lia) (tap_bit _ _ H _ _ _ A)
   (conj B E) (PhysicalPc.get _ _ H _ _ _ _ L)) as [W V].
 pose proof (capture_reset d st H after true _ _ _ _ _ U Reset S X ltac:(lia) W V) as Y.
 unfold sel,flag. rewrite Y. unfold flag. destruct (word st (id (accept c)) =? 1),b;reflexivity.
Qed.
Lemma value_mux c l r e z :
 atwidth (accept c) 1 -> atwidth r 32 ->
 drives l 32 (VExprCond (op (accept c)) e (op r)) -> Select.good d st 32 e z ->
 value32 st l = if sel st (accept c) then z else value32 st r.
Proof.
 intros A B L E. destruct (mux d st H _ _ _ 32 _ _ _ _ _ _ L ltac:(lia)
   (tap_bit _ _ H _ _ _ A) E (PhysicalPc.get _ _ H _ _ _ _ B)) as [_ V].
 change (rd d st (id l)=value 32 (if sel st (accept c) then z else value32 st r)) in V.
 rewrite (proj1 (typed _ _ H _ _ _ _ (width_of _ _ _ L))) in V.
 unfold value32 at 1. unfold word at 1. rewrite V;reflexivity.
Qed.
Theorem payload c p k i f t : valid c p k i f -> ExDivTag.valid c p t -> ExDivLoad.valid i ->
 sel st (halfop i)=false ->
 let u:=request st i t in
 DC.valid u /\
 pair st k = (if sel st (accept c) then DC.initial_data u else data st p) /\
 saved after p = (if sel st (accept c) then DC.load u else saved st p) /\
 y st k = DC.dvs (saved after p) /\
 sel after (is_half p) = (if sel st (accept c) then false else sel st (is_half p)).
Proof.
 intros (A & D & R0 & Q0 & M & N & V & O & X & Q & Y & Z0 & S) T I Full u.
 destruct (decoded _ _ H i I Full) as (B & L & J & NR & NQ).
 split;[exact B|].
 pose proof (value_mux _ _ _ _ 0 A R0 X (conj (ltac:(lia):0<=0<2^32) eq_refl)) as SX.
 pose proof (value_mux _ _ _ _ _ A Q0 Q L) as SQ.
 split.
 { change ((value32 st (x0 k),value32 st (q0 k))=(if sel st (accept c) then DC.initial_data u else data st p)). rewrite SX,SQ.
   destruct (sel st (accept c));reflexivity. }
 pose proof (value_mux _ _ _ _ _ A D Y J) as SY.
 pose proof (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ Y)) as [W E].
 pose proof (capture_reset d st H after true _ _ _ _ _ U Reset S Z0 ltac:(lia) W E) as SD.
 change (value32 after (divisor p)=value32 st (y0 k)) in SD.
 pose proof (bit_ff _ _ _ _ (want_rem st i) A M
   (read_bit _ _ H _ _ 1 (proj1 I) ltac:(lia) ltac:(lia))) as SR.
 pose proof (bit_ff _ _ _ _ _ A N NR) as SN.
 pose proof (bit_ff _ _ _ _ _ A V NQ) as SV.
 pose proof (bit_ff _ _ _ _ _ A O (tap_bit _ _ H _ _ _ (proj1 (proj2 I)))) as SO.
 pose proof (tags_capture _ _ _ H U R Reset _ _ _ T) as ST.
 split.
 - change (DC.Payload (DC.dest (saved after p)) (value32 after (divisor p))
      (sel after (is_rem p)) (sel after (nr p)) (sel after (nq p)) =
       (if sel st (accept c) then DC.load u else saved st p)).
   rewrite ST,SD,SY,SR,SN,SV. destruct (sel st (accept c));reflexivity.
 - split;[symmetry;exact SD|]. unfold sel in Full. rewrite Full in SO. exact SO.
Qed.
End Circuit.
End ExDivPayload.
