From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutSelect.
Import Frame NativeStore Select.

From Huma Require Import HumaDutLoadCore.

From Huma Require Import HumaDutStq.
Import Stq.

From Huma Require Import HumaDutStqUpdate HumaDutStqWrite.
Import StqUpdate StqWrite.
From Huma Require Import HumaDutStqStaTrRows.
Import StqStaTrRows LoadLogic.
From Huma Require Import HumaDutWbRobMask HumaDutStqFastTypeQBPayloadPins HumaDutStqFastTypeQPendingCheck HumaDutStqFastTypeQBPayloadFault HumaDutStqStaTrMux.
From Huma Require Import HumaDutGuard.
From Huma Require Import HumaDutTrace HumaDutStqStaBare HumaDutStqStaResult HumaDutStqStaMode
 HumaDutReadRoute HumaDutStqFastTypeQBSingleMiss HumaDutBus HumaDutLoadAddress.
Module PipelineDirectMiss.
Import StqStaBare Bus StqFastTypeQBPayloadFault StqFastTypeQBPayloadPins.
Definition wiring t r hi lo a b:=
 at_pin a 1 /\ at_pin b 1 /\ at_pin r 1 /\
 drives hi 1 (VExprCond (ref (StqStaBare.direct t)) (RV.lit 1 0) (ref a)) /\
 drives lo 1 (VExprCond (ref (StqStaBare.direct t)) (RV.lit 1 1) (ref b)) /\
 drives r 1 (VExprBinOp VBinEq (join 2 1 (ref hi) (ref lo)) (RV.lit 2 2)) /\
 conj_gate (StqStaTrRows.fault (resp t)) (ok_hit t) r.
Lemma paths:
 wiring t0 (Pin 96047 801 380) (Pin 285276 801 363) (Pin 285421 801 362) (Pin 285420 801 220) (Pin 285403 801 219) /\
 wiring t1 (Pin 96063 805 136) (Pin 284745 805 112) (Pin 284896 805 111) (Pin 284895 805 87) (Pin 284878 805 86) /\
 wiring t2 (Pin 96080 807 374) (Pin 284241 807 353) (Pin 284381 807 352) (Pin 284380 807 333) (Pin 284364 807 332).
Proof. vm_compute. repeat constructor. Qed.
Section Run.
Variables d st:State.
Hypothesis H:observed d st.
Hypothesis D:StqStaMode.direct st=true.
Local Notation G := (good d st).
Lemma port t r hi lo a b:well (resp t) -> StqStaBare.cert t -> wiring t r hi lo a b ->
 cut (StqStaTrMux.packed st (resp t)) 33 1=0.
Proof.
 intros Well (A&_ &C&F&_&_&X&Y&Z0&_) (P&Q&R&U&V&W&J).
 pose proof (flagbit _ _ H _ A) as Act.
 pose proof (conjunction _ _ H _ _ _ _ _ X Act (flagbit _ _ H bare (proj1 StqStaBare.checked))) as K.
 pose proof (conjunction _ _ H _ _ _ _ _ Y Act (flagbit _ _ H _ C)) as Addr.
 pose proof (conjunction _ _ H _ _ _ _ _ Z0 (flagbit _ _ H _ F) Addr) as Hit.
 pose proof (conjunction _ _ H _ _ _ _ _ J Hit (flagbit _ _ H _ R)) as Fault.
 assert (Clear:flag_of st (StqStaTrRows.fault (resp t))=false).
 { unfold flag_of at 1. rewrite (ReadRoute.bit_value _ _ _ _ Fault).
   destruct (flag_of st (active t)) eqn:B;[|now rewrite andb_false_l,!andb_false_r].
   rewrite (StqStaResult.bare_eq _ _ H),(StqStaMode.effective_dut _ _ H),D in K.
   assert (O:G 1 (RV.lit 1 0) 0) by (split;[lia|reflexivity]).
   assert (One:G 1 (RV.lit 1 1) 1) by (split;[lia|reflexivity]).
   pose proof (mux _ _ H _ _ _ _ _ _ _ _ _ _ U ltac:(lia) K O (full _ _ H _ 1 ltac:(lia) P)) as Hi.
   pose proof (mux _ _ H _ _ _ _ _ _ _ _ _ _ V ltac:(lia) K One (full _ _ H _ 1 ltac:(lia) Q)) as Lo.
   assert (Off:PhysicalGuard.read d st (id r) false).
   { apply (compute _ _ H _ _ _ _ _ _ W).
     pose proof (proj2 (LoadAddress.combine d st 1 1 _ _ _ _ ltac:(lia) ltac:(lia) Hi Lo)) as Bits.
     unfold ev,RV.resize,RV.cast. cbn [evalExpr]. change (ev d st (join 2 1 (ref hi) (ref lo))=value 2 1) in Bits. unfold ev in Bits. rewrite Bits. reflexivity. }
   unfold flag_of. rewrite (ReadRoute.bit_value _ _ _ _ Off),andb_false_r. reflexivity. }
 unfold StqStaTrMux.packed. rewrite cut_split by lia. cbn [Z.ltb Z.compare Pos.compare Pos.compare_cont].
 rewrite cut_split by lia. cbn [Z.ltb]. rewrite cut_zero by lia.
 unfold flag_of,flag in Clear. apply Z.eqb_neq in Clear.
 destruct (full _ _ H _ 1 ltac:(lia) (proj1 (proj2 Well))) as [L _].
 change (0<=word st (id (StqStaTrRows.fault (resp t)))<2) in L. change (word st (id (StqStaTrRows.fault (resp t))) mod 2=0). rewrite Z.mod_small by exact L. lia.
Qed.
Import StqStaTrMux.
Local Opaque StqUpdate.all tab port_at gates.
Lemma zero q:0<=q<64 -> miss st q=false.
Proof.
 intro Q. set (u:=port_at q). set (t:=gates q).
  destruct (StqStaTrRows.valid _ Q) as (X & Y & Z & K & L & V & P & M & N & R).
  fold t u in X,Y,Z,K,L,V,P,M,N,R.
  pose proof (StqWrite.flagbit _ _ H _ X) as A.
  pose proof (StqWrite.flagbit _ _ H _ Y) as B.
  pose proof (StqWrite.flagbit _ _ H _ Z) as C.
  destruct StqStaTrRows.ok as [S0 [S1 S2]].
  assert (O : G 35 (RV.lit 35 0) 0) by (split;[lia|reflexivity]).
  pose proof (mux _ _ H _ _ _ _ _ _ _ _ _ _ P ltac:(lia) A (read_reply _ _ H _ S0) O) as W0.
  pose proof (mux _ _ H _ _ _ _ _ _ _ _ _ _ M ltac:(lia) B (read_reply _ _ H _ S1) W0) as W1.
  pose proof (mux _ _ H _ _ _ _ _ _ _ _ _ _ N ltac:(lia) C (read_reply _ _ H _ S2) W1) as W2.
  pose proof (result _ _ H _ _ _ _ N (proj2 W2)) as D0.
  assert (O1:G 1 (RV.lit 1 0) 0) by (split;[lia|reflexivity]).
  assert (T:G 1 (RV.lit 1 1) 1) by (split;[lia|reflexivity]).
  pose proof (mux _ _ H _ _ _ _ _ _ _ _ _ _ K ltac:(lia) A T O1) as V0.
  pose proof (mux _ _ H _ _ _ _ _ _ _ _ _ _ L ltac:(lia) B T V0) as V1.
  pose proof (mux _ _ H _ _ _ _ _ _ _ _ _ _ V ltac:(lia) C T V1) as V2.
  destruct (StqUpdate.valid _ Q) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & P35 & _).
  assert (J:G 1 (ref (v2 t)) (Z.b2z (flag_of st (h2 t) || flag_of st (h1 t) || flag_of st (h0 t)))).
  { destruct (flag_of st (h2 t)),(flag_of st (h1 t)),(flag_of st (h0 t));exact V2. }
 destruct StqStaBare.checked as (_&C0&C1&C2).
 destruct paths as (P0&P1&P2).
 pose proof (port t0 _ _ _ _ _ S0 C0 P0) as F0.
 pose proof (port t1 _ _ _ _ _ S1 C1 P1) as F1.
 pose proof (port t2 _ _ _ _ _ S2 C2 P2) as F2.
 change (cut (packed st r0) 33 1=0) in F0.
 change (cut (packed st r1) 33 1=0) in F1.
 change (cut (packed st r2) 33 1=0) in F2.
 unfold miss. rewrite (StqFastTypeQBSingleMiss.enabled _ _ H _ _ _ _ (StqFastTypeQBSingleMiss.pin _ Q) P35 J).
 unfold grab. fold u. rewrite D0.
 destruct (flag_of st (h2 t)),(flag_of st (h1 t)),(flag_of st (h0 t));cbn [orb andb];
    try rewrite F0;try rewrite F1;try rewrite F2;reflexivity.
Qed.
End Run.
Theorem clear init env s k q:DutTrace.legal init env s k -> 0<=q<64 ->
 StqStaMode.direct (fst(s k))=true -> miss (fst(s k)) q=false.
Proof. intros L Q D. destruct (Frame.at_edge _ _ _ _ L) as [d H]. exact (zero _ _ H D q Q). Qed.
End PipelineDirectMiss.
