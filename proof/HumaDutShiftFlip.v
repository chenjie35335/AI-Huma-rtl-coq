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
Module ShiftFlip.
Import ShiftBits ShiftPack ExMulMask ExAluTree StatusBits ExAluLogic.
Definition pick1 l w i:=tap_expr 1 (ReadZero.t l w i).
Definition row ctl l w f j :=
 let i:=Z.of_nat j in atwidth (f i) 1 /\
 drives (f i) 1 (VExprCond (test ctl 21) (pick1 l w (31-i)) (pick1 l w i)).
Fixpoint rows ctl l w f xs:Prop:=match xs with
 | nil=>True
 | i::tl=>row ctl l w f i /\ rows ctl l w f tl end.
Definition wired ctl l w f:=rows ctl l w f (seq 0 32).
Lemma all_rows ctl l w f xs : rows ctl l w f xs -> Forall (row ctl l w f) xs.
Proof. induction xs as [|x xs IH];intro R;constructor;[exact (proj1 R)|exact (IH (proj2 R))]. Qed.
Section Run.
Variables d st:State.
Hypothesis H:observed d st.
Lemma read ctl l w f c :
 32<=w<2^32 -> atwidth l w -> proper 1 (ct ctl 21) -> ctlbit st ctl 21=negb (right c) ->
 wired ctl l w f -> forall i,0<=i<32 ->
 Z.testbit (data st (bank f)) i=Z.testbit (word st (id l)) (index c i).
Proof.
 intros W P T S F i I. rewrite bit_at by exact I.
 pose proof (proj1 (Forall_forall _ _) (all_rows _ _ _ _ _ F) (Z.to_nat i) (proj2 (in_seq 32 0 (Z.to_nat i)) ltac:(lia))) as R.
 unfold row in R. rewrite Z2Nat.id in R by lia. destruct R as [A B].
 assert (D:forall j,0<=j<32 -> Select.good d st 1 (pick1 l w j) (field (word st (id l)) j 1)).
 { intros j J. exact (good_tap _ _ H 1 (ReadZero.t l w j) ltac:(lia)
   ltac:(split;[exact P|change (0<=j /\ j+1<=w /\ w<2^32);lia])). }
 destruct (D i I) as [X E]. destruct (D (31-i) ltac:(lia)) as [Y L].
 pose proof (ExAluTree.bit_value _ _ H _ _ T S) as Q.
 assert (V:rd d st (id (f i))=value 1 (field (word st (id l)) (index c i) 1)).
 { apply (Frame.compute _ _ H _ _ _ _ _ _ B).
   apply Pack.resize_same;[lia|unfold index;destruct (right c);assumption|].
   unfold ev,test. cbn [evalExpr]. fold (ev d st). rewrite Q,E,L.
   unfold index. destruct (right c);reflexivity. }
 rewrite (proj2 (PhysicalPc.get _ _ H _ _ _ _ A)) in V. injection V as V.
 rewrite V,field_bit by (unfold index;destruct (right c);lia). now rewrite Z.add_0_l.
Qed.
End Run.
End ShiftFlip.
