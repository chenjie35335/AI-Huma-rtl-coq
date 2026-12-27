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
From Huma Require Import HumaDutExAlu HumaDutExAluTree HumaDutExAluLogic HumaDutExMulMask
 HumaDutExMulWinner HumaDutExMulResult HumaDutStatusBits.
From Huma Require Import HumaDutExAluAdd HumaDutExAluSelect HumaDutExAluCore HumaDutUpper.
From Huma Require Import HumaDutExImmediate HumaDutArbMerge.
From Huma Require Import HumaDutNpcNextCond HumaDutSeqCompare HumaDutReadTree.
From Huma Require Import HumaDutShiftRef HumaDutShiftBits.
From Huma Require Import HumaDutShiftPack.
From Huma Require Import HumaDutShiftLane.
Module ShiftInput.
Import ExImmediate ExAluLogic ExAluAdd StatusBits ShiftRef.
Definition command c := match c with
 | SLL=>2^22+2^21 | SRL=>2^22 | SRA=>2^22+2^19 end.
Section Run.
Variables d st:State.
Hypothesis H:observed d st.
Lemma bypass k t e f z w : proper 1 t -> ExAluTree.signal st t=false ->
 drives k w (VExprCond (tap_expr 1 t) e f) ->
 0<w -> (exists x,ev d st e=Sret x) -> Select.good d st w f z -> Select.good d st w (op k) z.
Proof.
 intros T M D N [x X] [Z Y]. pose proof (ExAluTree.bit_value _ _ H _ _ T M) as V.
 split;[exact Z|]. apply (Frame.compute _ _ H _ _ _ _ _ _ D).
 apply Pack.resize_same;[exact N|exact Z|]. unfold ev. cbn [evalExpr]. fold (ev d st).
 rewrite V,X,Y. reflexivity.
Qed.
Lemma inputs u r p c : Bus.routed d st -> ExAluLogic.wired u -> ExAluAdd.wired u r ->
 ShiftLane.wired u r p -> word st (id (ctrl u))=command c ->
 word st (id (ShiftLane.base p))=operand st (pa u) /\
 Select.good d st 5 (op (ShiftLane.amount p)) (field (operand st (pb u)) 0 5).
Proof.
 intros I [P [Q _]] (S & T & U & V & L & M & X & Y & A & B & C & D & F & G & J & K)
   (T1 & T2 & _ & _ & _ & D1 & W1 & D2 & W2 & _) Zero.
 assert (Ctx:ctlbit st (ctrl u) 3=false /\ ctlbit st (ctrl u) 4=false /\
    ctlbit st (ctrl u) 1=false /\ ctlbit st (ctrl u) 2=false).
 { unfold ctlbit,ExAluTree.signal,pick,ct,ReadZero.t. cbn [offset key]. rewrite Zero. destruct c;repeat split. }
 destruct Ctx as (Z & W & Y1 & Y2).
 pose proof (ExImmediate.read _ _ H _ P) as RA. pose proof (ExImmediate.read _ _ H _ Q) as RB.
  pose proof (ExAluAdd.bypass _ _ H _ _ _ _ _ S Z A (ex_intro _ _ (proj2 (ExMulMask.payload _ _ H _ X)))
     (good_tap _ _ H 16 _ ltac:(lia) M)) as H1.
  pose proof (ExAluAdd.bypass _ _ H _ _ _ _ _ T W B (I _ _ _ Y) H1) as H2.
  pose proof (ExAluAdd.bypass _ _ H _ _ _ _ _ T W C (ex_intro _ _ eq_refl) H2) as H3.
  pose proof (join_value d st 16 16 _ _ _ _ ltac:(lia) ltac:(lia) (proj2 H3)
     (proj2 (good_tap _ _ H 16 _ ltac:(lia) L))) as Z1.
  pose proof (ExMulWinner.read_word _ _ H _ 32 _ (proj1 M) RA) as Z2.
  change (pick st 16 (high (out (pa u)))) with (field (word st (id (out (pa u)))) 16 16) in Z1.
  change (pick st 16 (low (out (pa u)))) with (field (word st (id (out (pa u)))) 0 16) in Z1.
  rewrite Z2,combine in Z1 by exact (proj1 RA).
 split.
 - apply (ExMulWinner.read_word _ _ H _ _ _ W1).
   refine (bypass _ _ _ _ _ _ T2 Y2 D1 ltac:(lia) _ (conj (proj1 RA) Z1)).
   pose proof (proj2 (good_tap _ _ H 16 _ ltac:(lia) L)) as LL.
   eexists. exact (join_value d st 16 16 _ _ _ _ ltac:(lia) ltac:(lia) LL LL).
 - pose proof (ExMulWinner.read_word _ _ H _ 32 _ W2 RB) as B2. rewrite <- B2.
   refine (bypass _ _ _ _ _ _ T1 Y1 D2 ltac:(lia) _ _).
   + pose proof (slice_good _ _ H _ 0 4 _ _ W2 ltac:(lia) ltac:(lia) ltac:(lia)) as L4.
     eexists. exact (join_value d st 1 4 (RV.lit 1 0) _ 0 _ ltac:(lia) ltac:(lia) eq_refl (proj2 L4)).
   + exact (slice_good _ _ H _ 0 5 _ _ W2 ltac:(lia) ltac:(lia) ltac:(lia)).
Qed.
End Run.
End ShiftInput.
