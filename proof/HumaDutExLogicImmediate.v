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
Module ExLogicImmediate.
Import ExAlu ExAluLogic StatusBits ExAluTree ExAluSelect.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Lemma selected_bits m u a w c : wired m u a w -> flag st (id a)=arithmetic c -> word st (id (ctrl u))=control_word c ->
  ExAluTree.selected st m (arithmetic c).
Proof.
  intros (D & A & B & C & T) Y X.
  pose proof (derived d st H _ _ _ _ _ B) as P. pose proof (derived d st H _ _ _ _ _ C) as Q.
  unfold ExAluTree.selected,triggered,wordsel. rewrite A,P,Q,D.
  split;[exact Y|]. rewrite X.
  split;[destruct c;reflexivity|]. split;[destruct c;reflexivity|].
  split.
  - change (Forall (fun e => signal st (enable e)=false) (others m)).
    rewrite <- (Forall_map enable (fun t => signal st t=false)).
    destruct (map enable (others m)) as [|mm [|sh [|be [|pk [|un [|cl [|q tl]]]]]]];try contradiction.
    destruct T as (-> & -> & -> & E & F & G).
    pose proof (derived d st H _ _ _ _ _ E) as J. pose proof (derived d st H _ _ _ _ _ F) as K.
    pose proof (derived d st H _ _ _ _ _ G) as L. rewrite X in J,K,L.
    repeat constructor;try (rewrite J || rewrite K || rewrite L); try (destruct c;reflexivity).
    all: unfold signal,pick,ct,ReadZero.t;cbn [offset key];rewrite X;destruct c;reflexivity.
  - unfold signal,pick,ReadZero.t;cbn [offset key];rewrite X;destruct c;reflexivity.
Qed.
Lemma result_at u c :
 ExAluLogic.wired u -> word st (id (ctrl u))=control_word c -> arithmetic c=false ->
 word st (id (final u))=result c (ExImmediate.operand st (pa u)) (ExImmediate.operand st (pb u)).
Proof.
 intros (P & Q & R & S & U & V & W & D & E & F) X K.
 assert (Bits: ctlbit st (ctrl u) 26=false /\ ctlbit st (ctrl u) 27=false /\
  ctlbit st (ctrl u) 30=(match c with AND => true | _ => false end) /\
  ctlbit st (ctrl u) 29=(match c with OR => true | _ => false end) /\
  ctlbit st (ctrl u) 28=(match c with XOR => true | _ => false end)).
 { unfold ctlbit,signal,pick,ct,ReadZero.t. cbn [offset key]. rewrite X.
   destruct c;try discriminate;repeat split;reflexivity. }
 destruct Bits as (I & J & C1 & C2 & C3).
 pose proof (ExImmediate.read _ _ H _ P) as A.
 pose proof (pick_false _ _ H _ _ _ _ _ _ S J (pick_false _ _ H _ _ _ _ _ _ R I
   (ExImmediate.read _ _ H _ Q))) as B.
  pose proof (term _ _ H _ _ _ _ _ _ _ _ _ U A B C1) as L.
  pose proof (term _ _ H _ _ _ _ _ _ _ _ _ V A B C2) as M.
  pose proof (term _ _ H _ _ _ _ _ _ _ _ _ W A B C3) as N.
  pose proof (ArbMerge.pair _ _ H _ _ _ _ _ D L M) as G1.
  pose proof (ArbMerge.pair _ _ H _ _ _ _ _ E G1 N) as G2.
  pose proof (ExMulWinner.read_word _ _ H _ _ _ F G2) as Z.
  destruct c;try discriminate;rewrite ?Z.lor_0_l,?Z.lor_0_r in Z;exact Z.
Qed.
End Circuit.
Definition issued st u a c x y :=
 flag st (id a)=arithmetic c /\ word st (id (ctrl u))=control_word c /\
 flag st (id (sel (pb u)))=true /\ word st (id (imm (pb u)))=y /\
 flag st (id (sel (pa u)))=false /\ val st (pa u)=x.
Lemma driven d st m u r a w c x y : observed d st -> Bus.routed d st ->
 ExAluCore.wired m u r -> ExAluSelect.wired m u a w ->
 arithmetic c=false -> issued st u a c x y ->
 word st (id (bus m))=result c x y.
Proof.
 intros H I (M & U & R & A & B) V K (F & Z & J & T & Y & W).
 rewrite (ExAluTree.run _ _ H _ _ M (selected_bits _ _ H _ _ _ _ _ V F Z)),K,B.
 pose proof (result_at _ _ H _ _ U Z K) as G.
 unfold ExImmediate.operand in G. rewrite J,T,Y,W in G. exact G.
Qed.
End ExLogicImmediate.
