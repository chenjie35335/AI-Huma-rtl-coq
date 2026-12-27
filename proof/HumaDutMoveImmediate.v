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
From Huma Require Import HumaDutLoadCore HumaDutLoadDecode.
From Huma Require Import HumaDutLoadAddress.
Import LoadLogic.
From Huma Require Import HumaDutResult HumaDutDest HumaDutCsrIrq HumaDutReadRoute.
Import Result.
From Huma Require Import HumaDutReclaim HumaDutEdgeRetire.
From Huma Require Import HumaDutRobFlags HumaDutPriority HumaDutIrqWindow HumaDutEdge
 HumaDutRobDoneBase.
Import Done.
From Huma Require Import HumaDutRobDoneWinner HumaDutRobDoneGrant HumaDutRobDoneHead
 HumaDutRobDoneCursor HumaDutRobDoneCapacity HumaDutInput HumaDutRetire HumaDutWbBase.
From Huma Require Import HumaDutRobDoneExecute HumaDutRobDoneIssueData HumaDutNpcNextPacket HumaDutRobDoneIssue
 HumaDutNpcNextHistory HumaDutNpcNextOrigin HumaDutNpcNextPort HumaDutNpcNextLife
 HumaDutNpcNextProducer HumaDutWbRobRetained HumaDutStqWrite HumaDutArbBus HumaDutCapture HumaDutMatchExtract.
From Huma Require Import HumaDutNpcDeepLaunch HumaDutNpcNextBru HumaDutNpcNextCond.
From Huma Require Import HumaDutReadZero HumaDutExAluWinner HumaDutPrfEdge HumaDutPc.
From Huma Require Import HumaDutNpcNextDirect HumaDutNpcNextIndirect HumaDutNpcNextField HumaDutNpcNextImm
  HumaDutStatusBits HumaDutExMulProduct HumaDutLoadHistory HumaDutPclenDecode HumaDutPclenIdu HumaDutMatchDecodeBus.
From Huma Require Import HumaDutNpcDeepFormats HumaDutNpcDeepVector HumaDutArb HumaDutArbGate
  HumaDutStqFastTypeTree HumaDutStqFastTypePins HumaDutStqFastTypeGate HumaDutStqFastTypeEval
  HumaDutGprPositiveBit HumaDutMatchFtqLogic.
From Huma Require Import HumaDutNpcDeepDecode HumaDutNpcDeepPins HumaDutStqFastTypeAlu
 HumaDutSeqFetch HumaDutGprOpPins HumaDutGprPositiveOp HumaDutTrapLogic HumaDutGprPositivePins.
From Huma Require Import HumaDutStqWrite.
Module MoveImmediate.
Import ReadZero ArbBus NpcDeepFormats NpcDeepVector NpcDeepDecode StqFastTypeTree StqFastTypeGate StqFastTypeEval.
Lemma wires i : (i<8)%nat ->
 let v:=bits (StqFastTypePins.port i) in exact_at v 19=true /\ eval_at v 19=491524.
Proof. intro I. do 8 (destruct i;[vm_compute;split;reflexivity|]);lia. Qed.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Lemma selected v i : atwidth v 22 -> observe (word st (id v))=observe 491524 ->
  0<=i<7 \/ i=10 \/ 17<=i<22 ->
  ev d st (tap_expr 1 (t v 22 i))=value 1 (Z.b2z (Z.testbit 491524 i)).
Proof.
  intros W E I. apply (GprPositiveBit.tap _ _ H v 22 i _ W ltac:(lia) ltac:(lia)).
  assert (M:Z.testbit 4189951 i=true).
  { assert (R: i=Z.of_nat (Z.to_nat i)) by lia. rewrite R. remember (Z.to_nat i) as n.
    do 22 (destruct n;[first [reflexivity|lia]|]);lia. }
  apply (f_equal (fun x=>Z.testbit x i)) in E. cbv beta in E. unfold observe in E.
  rewrite !Z.land_spec,M,!andb_true_r in E. exact E.
Qed.
Lemma decode p v q f : circuit p v q f -> atwidth q 43 -> atwidth v 22 ->
  observe (word st (id v))=observe 491524 -> PhysicalGuard.read d st (id f) true ->
  word st (id (imm p))=NpcNextIndirect.immediate (insn st q).
Proof.
  intros (A & B & C & D & E & F & G0 & P & R & S & T & U & V & Y) W Z0 Obs X.
  destruct (shapes _ W) as (A0 & B0 & C0 & D0 & E0 & F0 & G1).
  pose proof (masked _ _ H _ _ _ _ _ A (evaluate _ _ _ H A0) (selected _ 0 Z0 Obs ltac:(lia))) as M0.
  pose proof (masked _ _ H _ _ _ _ _ B (evaluate _ _ _ H B0) (selected _ 1 Z0 Obs ltac:(lia))) as M1.
  pose proof (masked _ _ H _ _ _ _ _ C (evaluate _ _ _ H C0) (selected _ 2 Z0 Obs ltac:(lia))) as M2.
  pose proof (masked _ _ H _ _ _ _ _ D (evaluate _ _ _ H D0) (selected _ 3 Z0 Obs ltac:(lia))) as M3.
  pose proof (masked _ _ H _ _ _ _ _ E (evaluate _ _ _ H E0) (selected _ 4 Z0 Obs ltac:(lia))) as M4.
  pose proof (masked _ _ H _ _ _ _ _ F (evaluate _ _ _ H F0) (selected _ 5 Z0 Obs ltac:(lia))) as M5.
  pose proof (masked _ _ H _ _ _ _ _ G0 (evaluate _ _ _ H G1) (selected _ 6 Z0 Obs ltac:(lia))) as M6.
  pose proof (merge _ _ H _ _ _ _ _ P M0 M1) as N1.
  pose proof (merge _ _ H _ _ _ _ _ R N1 M2) as N2.
  pose proof (merge _ _ H _ _ _ _ _ S N2 M3) as N3.
  pose proof (merge _ _ H _ _ _ _ _ T N3 M4) as N4.
  pose proof (merge _ _ H _ _ _ _ _ U N4 M5) as N5.
  pose proof (merge _ _ H _ _ _ _ _ V N5 M6) as N6.
  rewrite (MatchFtqBus.same d st _ _ _ (masked _ _ H _ _ _ _ true Y N6 X)).
  - change ((Z.lor (Z.lor (Z.lor (Z.lor (Z.lor (Z.lor 0 0) (val st (fmt2 q))) 0) 0) 0) 0) = NpcNextIndirect.immediate (insn st q)).
    rewrite ?Z.lor_0_l,?Z.lor_0_r. apply NpcDeepFormats.indirect.
Qed.
End Circuit.
Lemma decoded d st i k : observed d st -> (i<8)%nat ->
 let x:=StqFastTypePins.port i in let q:=queue x in
 code st q=k -> accepts st q=true ->
 exact_at (bits x) k=true -> Z.shiftr (eval_at (bits x) k) 17=3 ->
 word st (id (raw x))=3 /\
 observe (word st (id (root (bits x))))=eval_at (bits x) k /\
 atwidth q 43 /\ atwidth (root (bits x)) 22 /\ PhysicalGuard.read d st (id (valid x)) true.
Proof.
 intros H I x q K Accepted L0 T0.
 destruct (StqFastTypePins.each _ I) as (Q & T & A & D & _).
 fold x q in Q,T,A,D.
 destruct (NpcDeepVector.vector _ _ H _ Q _ T) as (z & P & O).
 fold x q in O. rewrite K in O. specialize (O L0).
 pose proof (MatchFtqBus.same _ _ _ _ _ P) as E.
 assert (U:atwidth (root (bits x)) 22).
 { destruct (bits x);cbn [tree root] in T |- *;
   [|destruct T as (_ & _ & _ & T)|destruct T as [_ [_ T]]];exact (width_of _ _ _ T). }
 destruct (good_tap d st H 5 (t (root (bits x)) 22 17) ltac:(lia)
   ltac:(split;[exact U|cbn [t offset size];lia])) as [L G].
 pose proof (upper_ok z (proj1 P)) as B.
 assert (J:pick st 5 (t (root (bits x)) 22 17)=upper z).
 { change (bitSlice (word st (id (root (bits x)))) 17 22=upper z).
   rewrite E,bitSlice_alt by lia. unfold bitSlice',upper. rewrite Z.shiftr_div_pow2 by lia.
   unfold upper in B. rewrite Z.shiftr_div_pow2 in B by lia. exact (Z.mod_small _ _ B). }
 rewrite J in G.
 assert (V:PhysicalGuard.read d st (id (valid x)) (accepts st q)).
 { destruct (good_tap d st H 1 (t q 43 10) ltac:(lia)
      ltac:(split;[exact Q|cbn [t offset size];lia])) as [K0 R].
   apply (compute _ _ H _ _ _ _ _ _ A). fold q.
   unfold ev,RV.resize,RV.cast,accepts in *. cbn [evalExpr sfbits]. rewrite R.
   destruct (bool1 _ K0) as [b Z]. rewrite Z. destruct b;reflexivity. }
 assert (M:good d st 5 (op (raw x)) (if accepts st q then upper z else 0)).
 { split;[destruct (accepts _ _);lia|].
   apply (compute _ _ H _ _ _ _ _ _ D).
   apply Pack.resize_same;[lia|destruct (accepts _ _);lia|].
   unfold ev,band,repeat5,op,join,node,RV.cast. cbn [evalExpr sfbits].
   unfold ev in G. unfold PhysicalGuard.read in V. rewrite G,V.
   destruct (accepts st q).
   - change (value 5 (Z.land (upper z mod 2^5 mod 2^5) (Z.ones 5))=value 5 (upper z)).
     now rewrite Z.land_ones,!Z.mod_mod,(Z.mod_small _ _ B) by lia.
   - change (value 5 (Z.land (upper z mod 2^5 mod 2^5) 0)=value 5 0). now rewrite Z.land_0_r. }
 rewrite Accepted in M. split.
 { rewrite (MatchFtqBus.same _ _ _ _ _ M).
   apply (f_equal (fun w=>Z.shiftr w 17)) in O. cbv beta in O. unfold observe in O.
   rewrite Z.shiftr_land,T0 in O. change (Z.land (upper z) (Z.ones 5)=3) in O.
   now rewrite Z.land_ones,(Z.mod_small _ _ B) in O by lia. }
 rewrite E. rewrite Accepted in V. exact (conj O (conj Q (conj U V))).
Qed.
Lemma fields d st i : observed d st -> (i<8)%nat ->
 let x:=StqFastTypePins.port i in let q:=queue x in
 code st q=19 -> accepts st q=true ->
 word st (id (raw x))=3 /\
 word st (id (NpcDeepDecode.imm (NpcDeepPins.pin i)))=NpcNextIndirect.immediate (insn st q) /\
 word st (id (GprOpPins.f3 (GprOpPins.pin i))) = pick st 3 (t q 43 23).
Proof.
 intros H I x q K Accepted.
 destruct (wires _ I) as [L0 M0].
 destruct (decoded _ _ i 19 H I K Accepted L0 ltac:(rewrite M0;reflexivity)) as (R&Obs&Q&U&V).
 split;[exact R|]. fold x q in Obs,Q,U,V,M0. rewrite M0 in Obs.
 split;[exact (decode _ _ H _ _ _ _ (NpcDeepPins.verify _ I) Q U Obs V)|].
 pose proof (selected _ _ H _ 10 U Obs (or_intror (or_introl eq_refl))) as Fn.
 set (p:=GprOpPins.pin i).
 destruct (GprOpPins.verified _ I) as (_ & _ & _ & Sel & F3 & _).
 fold p x q in Sel,F3.
 destruct (GprPositiveOp.piece_value _ _ H _ Q 23 3 ltac:(lia) ltac:(lia) ltac:(lia)) as [N3 E3].
 set (u:=pick st 3 (t q 43 23)) in *.
 assert (Sel3:rd d st (id (GprOpPins.muxed p))=value 3 u).
 { apply (compute _ _ H _ _ _ _ _ _ Sel).
   apply Pack.resize_same;[lia|exact N3|]. unfold ev. cbn [evalExpr]. unfold ev in Fn,E3.
   now rewrite Fn,E3. }
 refine (MatchFtqBus.same d st _ _ _ (conj N3 _)).
 apply (compute _ _ H _ _ _ _ _ _ F3).
 apply Pack.resize_same;[lia|exact N3|]. unfold ev,band,GprOpPins.repeat3,op,node,join,RV.cast.
 cbn [evalExpr sfbits]. unfold rd in Sel3. unfold PhysicalGuard.read in V. rewrite Sel3,V.
 change (value 3 (Z.land (u mod 2^3 mod 2^3) (Z.ones 3))=value 3 u).
 now rewrite Z.land_ones,!Z.mod_mod,(Z.mod_small _ _ N3) by lia.
Qed.
Lemma low x : NpcNextIndirect.immediate x=0 -> bitSlice x 20 32=0.
Proof.
 intro A. pose proof (f_equal (fun y=>StqWrite.cut y 0 12) A) as E.
 cbv beta in E. unfold NpcNextIndirect.immediate,NpcNextField.field,StatusBits.field in E.
 cbv zeta in E. rewrite StqWrite.cut_split in E by lia. change (StqWrite.cut (bitSlice x 20 32) 0 12=0) in E.
 rewrite StqWrite.cut_zero,Z.mod_small in E by first [lia|exact (bitSlice_bounds 20 32 x)].
 exact E.
Qed.
End MoveImmediate.
