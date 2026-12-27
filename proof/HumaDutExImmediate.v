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
Module ExImmediate.
Import ExAlu ExAluLogic StatusBits ExAluAdd.
Definition operand st p :=
 if flag st (id (sel p)) then word st (id (imm p)) else val st p.
Section Run.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation E := (ev d st).
Lemma read p : port_ok p -> Select.good d st 32 (op (out p)) (operand st p).
Proof.
 intros (S & I & A & M).
 exact (LoadLogic.mux _ _ H _ _ _ 32 _ _ _ _ _ _ M ltac:(lia) (tap_bit _ _ H _ _ _ S)
    (PhysicalPc.get _ _ H _ _ _ _ I) (PhysicalPc.get _ _ H _ _ _ _ A)).
Qed.
Lemma plus_value u r : Bus.routed d st -> ExAluLogic.wired u -> ExAluAdd.wired u r ->
 word st (id (ctrl u))=0 ->
 word st (id (answer r)) = (operand st (pa u)+operand st (pb u)) mod 2^32.
Proof.
 intros I [P [Q _]] (S & T & U & V & L & M & X & Y & A & B & C & D & F & G & J & K) Zero.
 assert (Ctx:ctlbit st (ctrl u) 3=false /\ ctlbit st (ctrl u) 4=false /\
    pick st 2 (amount u)=0 /\ ctlbit st (ctrl u) 35=false).
 { unfold ctlbit,ExAluTree.signal,pick,amount,ct,ReadZero.t. cbn [offset key]. rewrite Zero. repeat split. }
 destruct Ctx as (Z & W & R & E0).
 pose proof (read _ P) as RA. pose proof (read _ Q) as RB.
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
  pose proof (proj2 (good_tap _ _ H 2 _ ltac:(lia) V)) as Z3. rewrite R in Z3.
  assert (Z4:Select.good d st 32 (op (shifted r)) (operand st (pa u))).
  { split;[exact (proj1 RA)|]. apply (Frame.compute _ _ H _ _ _ _ _ _ D).
    apply Pack.resize_same;[lia|exact (proj1 RA)|]. unfold ev,shift. cbn [evalExpr]. fold (ev d st).
    change (16+16) with 32 in Z1. rewrite Z1,Z3.
    set (x:=operand st (pa u)).
    change (value 32 (Z.shiftl (x mod 2^32) 0) = value 32 x).
    unfold x. rewrite Z.shiftl_0_r,(Z.mod_small _ _ (proj1 RA)) by lia. reflexivity. }
  pose proof (ExAluLogic.choose _ _ H _ _ _ _ _ _ _ J U E0
     (evaluate _ _ H _ _ _ _ _ _ F Z4 RB) (evaluate _ _ H _ _ _ _ _ _ G Z4 RB)) as Z5.

 exact (ExMulWinner.read_word _ _ H _ _ _ K Z5).
Qed.
Theorem run m u r : Bus.routed d st -> ExAluCore.wired m u r ->
 ExAluTree.selected st m true -> word st (id (ctrl u))=0 ->
 word st (id (ExAluTree.bus m)) = (operand st (pa u)+operand st (pb u)) mod 2^32.
Proof.
 intros I (M & U & R & A & _) T Z. rewrite (ExAluTree.run _ _ H _ _ M T),A.
 exact (plus_value _ _ I U R Z).
Qed.
End Run.
Import ExAluTree ExAluSelect.
Lemma add_bits d st m u a w : observed d st -> wired m u a w -> flag st (id a)=true -> word st (id (ctrl u))=0 ->
  ExAluTree.selected st m true.
Proof.
  intros H (D & A & B & C & T) Y X.
  pose proof (derived d st H _ _ _ _ _ B) as P. pose proof (derived d st H _ _ _ _ _ C) as Q.
  unfold ExAluTree.selected,triggered,wordsel. rewrite A,P,Q,D.
  split;[exact Y|]. rewrite X.
  split;[reflexivity|]. split;[reflexivity|].
  split.
  - change (Forall (fun e => signal st (enable e)=false) (others m)).
    rewrite <- (Forall_map enable (fun t => signal st t=false)).
    destruct (map enable (others m)) as [|mm [|sh [|be [|pk [|un [|cl [|q tl]]]]]]];try contradiction.
    destruct T as (-> & -> & -> & E & F & G).
    pose proof (derived d st H _ _ _ _ _ E) as J. pose proof (derived d st H _ _ _ _ _ F) as K.
    pose proof (derived d st H _ _ _ _ _ G) as L. rewrite X in J,K,L.
    repeat constructor;try (rewrite J || rewrite K || rewrite L); try (reflexivity).
    all: unfold signal,pick,ct,ReadZero.t;cbn [offset key];rewrite X;reflexivity.
  - unfold signal,pick,ReadZero.t;cbn [offset key];rewrite X;reflexivity.
Qed.

Definition issued st u a (use_pc:bool) x y :=
 flag st (id a)=true /\ word st (id (ctrl u))=0 /\
 flag st (id (sel (pb u)))=true /\ word st (id (imm (pb u)))=y /\
 flag st (id (sel (pa u)))=use_pc /\
 (if use_pc then word st (id (imm (pa u))) else val st (pa u))=x.
Lemma driven d st m u r a w use_pc x y : observed d st -> Bus.routed d st ->
 ExAluCore.wired m u r -> ExAluSelect.wired m u a w ->
 issued st u a use_pc x y ->
 word st (id (bus m))=(x+y) mod 2^32.
Proof.
 intros H I C V (F & Z & B & U & Y & W).
 rewrite (ExImmediate.run _ _ H _ _ _ I C (add_bits _ _ _ _ _ _ H V F Z) Z).
 unfold operand. now rewrite B,U,Y,W.
Qed.
End ExImmediate.
