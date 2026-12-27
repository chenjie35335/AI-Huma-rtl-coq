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
From Huma Require Import HumaDutArbIssue HumaDutArbProducer HumaDutUValue.
From Huma Require Import HumaDutArbExec HumaDutArbInteger.
From Huma Require Import HumaDutExAlu HumaDutExMulMask HumaDutExMulWinner HumaDutArbGate HumaDutArbMerge.
Module ExAluTree.
Import ExMulMask.
Record arm := Arm { packet_in:packet; enable:tap; masked:link; total:link }.
Definition plain l w := Tap (id l) w None (page l) (idx l).
Definition signal st t := pick st 1 t =? 1.
Definition triggered st a := signal st (enable a).
Definition valid_arm a := proper 1 (enable a) /\ stage 32 fill (masked a) (packet_in a) (tap_expr 1 (enable a)).
Definition joined prev a := valid_arm a /\ drives (total a) 32
   (VExprBinOp VBinBOr (op prev) (op (masked a))).
Fixpoint tree prev xs k :=
  match xs with
  | [] => prev=k
  | a::tl => joined prev a /\ tree (total a) tl k
  end.
Record mux := Mux { adder:arm; compare:arm; logical_arm:arm; others:list arm; raw:link;
  control:link; bus:link }.
Definition wordsel m := ReadZero.t (control m) 36 5.
Definition short l :=
  let s:=Pin 1 (ReadZero.t l 32 15) in
  let t:=Cat s s in let u:=Cat t t in
  Cat s (Cat (Cat u u) (Cat u (Cat t (Cat s (Pin 16 (ReadZero.t l 32 0)))))).
Definition wired m :=
  valid_arm (adder m) /\ joined (masked (adder m)) (compare m) /\
  joined (total (compare m)) (logical_arm m) /\ tree (total (logical_arm m)) (others m) (raw m) /\
  valid (short (raw m)) /\ proper 1 (wordsel m) /\ atwidth (bus m) 32 /\
  drives (bus m) 32 (VExprCond (tap_expr 1 (wordsel m)) (expr (short (raw m))) (op (raw m))).
Definition selected st m (add:bool) :=
  triggered st (adder m) = add /\ triggered st (compare m) = false /\
  triggered st (logical_arm m) = negb add /\ Forall (fun a => triggered st a = false) (others m) /\
  signal st (wordsel m) = false.
Section Run.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation G := (Select.good d st 32).
Lemma bit_value t b : proper 1 t -> signal st t = b ->
  ev d st (tap_expr 1 t) = value 1 (Z.b2z b).
Proof.
  intros T <-. unfold signal. destruct (good_tap _ _ H 1 _ ltac:(lia) T) as [V A]. rewrite A.
  change (0<=pick st 1 t<2) in V. assert (pick st 1 t=0 \/ pick st 1 t=1) as [->| ->] by lia;reflexivity.
Qed.
Lemma mask a b : valid_arm a -> triggered st a = b ->
  G (op (masked a)) (if b then data st (packet_in a) else 0).
Proof.
  intros [P V] T.
  exact (ExMulMask.masked _ _ H 32 _ _ _ _ _ ltac:(lia) (ArbGate.expand d st) V (bit_value _ _ P T)).
Qed.
Lemma ignore prev a x : joined prev a -> triggered st a = false ->
  G (op prev) x -> G (op (total a)) x.
Proof.
  intros [V D] T P. exact (merge _ _ H 32 _ _ _ _ ltac:(lia) D P (mask _ _ V T)).
Qed.
Lemma tail prev xs k x : tree prev xs k -> Forall (fun a => triggered st a = false) xs ->
  G (op prev) x -> G (op k) x.
Proof.
  revert prev. induction xs as [|a tl IH];intros prev T F P.
  - change (prev=k) in T. now subst.
  - destruct T as [A V]. inversion F;subst. eapply IH;[exact V|eassumption|].
    eapply ignore; eassumption.
Qed.
Lemma run m add : wired m -> selected st m add ->
  word st (id (bus m)) = data st (packet_in (if add then adder m else logical_arm m)).
Proof.
  intros (V & C & [L D] & T & S & W & Q & Z) (A & B & F & I & U).
  pose proof (ignore _ _ _ C B (mask _ _ V A)) as P.
  pose proof (ArbMerge.pair _ _ H _ _ _ _ _ D P (mask _ _ L F)) as R.
  assert (J:G (op (total (logical_arm m))) (data st (packet_in (if add then adder m else logical_arm m)))).
  { destruct add.
    - cbn [negb] in R. rewrite Z.lor_0_l in R. exact R.
    - cbn [negb] in R. rewrite Z.lor_0_r in R. exact R. }
  destruct (tail _ _ _ _ T I J) as [N E].
  pose proof (proj2 (payload _ _ H _ S)) as X.
  pose proof (bit_value _ _ W U) as Y.
  apply (ExMulWinner.read_word _ _ H _ _ _ Q). split;[exact N|].
  apply (Frame.compute _ _ H _ _ _ _ _ _ Z). apply Pack.resize_same;[lia|exact N|].
  unfold ev. cbn [evalExpr]. fold (ev d st). rewrite E,X,Y. reflexivity.
Qed.
End Run.
End ExAluTree.
