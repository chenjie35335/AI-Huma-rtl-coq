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
From Huma Require Import HumaDutShiftInput HumaDutShiftLane HumaDutShiftFlip.
Module ShiftCore.
Import ShiftPack ShiftLane ShiftBits ExMulMask ExAluTree ExAluLogic StatusBits.
Section Run.
Variables d st:State.
Hypothesis H:observed d st.
Lemma extend u r p c :
 ShiftLane.wired u r p -> word st (id (ctrl u))=ShiftInput.command c ->
 forall i,0<=i<64 -> Z.testbit (data st (arg p)) i=extended c (word st (id (base p))) i.
Proof.
 intros (_ & _ & T & U & V & _ & A & _ & _ & F & J & K & D & _ & P & Q & _) Zero.
 assert (Ctx:ctlbit st (ctrl u) 19=arithmetic c /\ ctlbit st (ctrl u) 20=false /\
    ctlbit st (ctrl u) 21=negb (right c)).
 { unfold ctlbit,signal,pick,ct,ReadZero.t. cbn [offset key]. rewrite Zero. destruct c;repeat split. }
 destruct Ctx as (S0 & X & Y).
 intros i I. unfold arg. cbn [data width]. unfold lo. rewrite width32. unfold extended.
 rewrite part_bit by lia. destruct (i <? 32) eqn:C.
 - apply Z.ltb_lt in C. exact (ShiftFlip.read _ _ H _ _ 32 _ c ltac:(lia) A V Y F i ltac:(lia)).
 - apply Z.ltb_ge in C.
   destruct P as (_ & _ & [_ [Loc _]] & Valid).
   pose proof (payload _ _ H _ Q) as B. unfold hi in B. rewrite width32 in B. fold (hi p) in B.
   pose proof (ShiftInput.bypass _ _ H _ _ _ _ _ _ U X D ltac:(lia)
     (ex_intro _ _ (proj2 (payload _ _ H _ Valid))) B) as G.
   change (atwidth (high p) 32) in Loc. change (pick st 32 (plain (high p) 32)) with (word st (id (high p))). rewrite (ExMulWinner.read_word _ _ H _ _ _ Loc G).
   unfold hi. rewrite bit_at by lia.
   pose proof (ExAluTree.bit_value _ _ H _ _ T S0) as E.
   destruct (slice_good _ _ H _ 31 1 _ _ A ltac:(lia) ltac:(lia) ltac:(lia)) as [W Z0].
   set (x:=word st (id (base p))) in *.
   assert (Z1:rd d st (id (signbit p))=value 1 (Z.b2z (arithmetic c && Z.testbit x 31))).
   { apply (Frame.compute _ _ H _ _ _ _ _ _ J).
     unfold ev,test,ct,field_at,ReadZero.t,RV.resize,RV.cast. cbn [evalExpr sfbits].
     unfold ev,ct,ReadZero.t in E. unfold ev,slice in Z0.
     rewrite E. change (ev d st (tap_expr 1 (ReadZero.t (base p) 32 31))=value 1 (field x 31 1)) in Z0. unfold ev,ReadZero.t in Z0. rewrite Z0.
     replace (Z.testbit x 31) with (Z.testbit (field x 31 1) 0) by (rewrite field_bit by lia;reflexivity).
     change (0<=field x 31 1<2) in W.
     assert (field x 31 1=0 \/ field x 31 1=1) as [->| ->] by lia; destruct (arithmetic c);reflexivity. }
   rewrite (proj2 (PhysicalPc.get _ _ H _ _ _ _ K)) in Z1. injection Z1 as Z1.
   change (word st (id (signbit p))=Z.b2z (arithmetic c && Z.testbit x 31)) in Z1. rewrite Z1. destruct (arithmetic c && Z.testbit x 31);reflexivity.
Qed.
End Run.
End ShiftCore.
