From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaNative HumaDutGuard.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack.
Import Frame NativeStore Pack.
From Huma Require Import HumaDutBus.
Import Bus.

From Huma Require Import HumaDutReadZero.

From Huma Require Import HumaDutNpcDeepVector HumaDutStqFastTypeTree HumaDutStqFastTypePins
 HumaDutStqFastTypeGate HumaDutStqFastTypeEval HumaDutMatchFtqLogic.
From Huma Require Import HumaDutNpcDeepDecode HumaDutNpcDeepPins HumaDutGprOpPins
 HumaDutGprPositiveOp.
From Huma Require Import HumaDutPipelineImmediateDecode.

From Huma Require Import HumaDutArbBus HumaDutNpcDeepDecode HumaDutNpcDeepFormats HumaDutNpcNextIndirect.
Module PipelineLoadAgRaw.
Import NpcDeepDecode NpcDeepFormats ReadZero ArbBus NpcDeepVector PipelineImmediateDecode StqFastTypeTree StqFastTypeGate StqFastTypeEval.
Lemma wires i : (i<8)%nat -> let v:=StqFastTypeTree.bits (StqFastTypePins.port i) in
 exact_at v 3=true /\ eval_at v 3=observe 753668.
Proof. intro I. do 8 (destruct i;[vm_compute;split;reflexivity|]);lia. Qed.
Lemma decode d st (H:observed d st) p v q f : circuit p v q f -> atwidth q 43 -> atwidth v 22 ->
 observe (word st (id v))=observe 753668 -> PhysicalGuard.read d st (id f) true ->
 word st (id (imm p))=NpcNextIndirect.immediate (insn st q).
Proof.
  intros (A & B & C & D & E & F & G0 & P & R & S & T & U & V & Y) W Z0 Obs X.
  destruct (shapes _ W) as (A0 & B0 & C0 & D0 & E0 & F0 & G1).
  pose proof (NpcDeepDecode.masked _ _ H _ _ _ _ _ A (evaluate _ _ _ H A0) (selected_value _ _ H _ _ 0 Z0 Obs ltac:(lia))) as M0.
  pose proof (NpcDeepDecode.masked _ _ H _ _ _ _ _ B (evaluate _ _ _ H B0) (selected_value _ _ H _ _ 1 Z0 Obs ltac:(lia))) as M1.
  pose proof (NpcDeepDecode.masked _ _ H _ _ _ _ _ C (evaluate _ _ _ H C0) (selected_value _ _ H _ _ 2 Z0 Obs ltac:(lia))) as M2.
  pose proof (NpcDeepDecode.masked _ _ H _ _ _ _ _ D (evaluate _ _ _ H D0) (selected_value _ _ H _ _ 3 Z0 Obs ltac:(lia))) as M3.
  pose proof (NpcDeepDecode.masked _ _ H _ _ _ _ _ E (evaluate _ _ _ H E0) (selected_value _ _ H _ _ 4 Z0 Obs ltac:(lia))) as M4.
  pose proof (NpcDeepDecode.masked _ _ H _ _ _ _ _ F (evaluate _ _ _ H F0) (selected_value _ _ H _ _ 5 Z0 Obs ltac:(lia))) as M5.
  pose proof (NpcDeepDecode.masked _ _ H _ _ _ _ _ G0 (evaluate _ _ _ H G1) (selected_value _ _ H _ _ 6 Z0 Obs ltac:(lia))) as M6.
  pose proof (merge _ _ H _ _ _ _ _ P M0 M1) as N1.
  pose proof (merge _ _ H _ _ _ _ _ R N1 M2) as N2.
  pose proof (merge _ _ H _ _ _ _ _ S N2 M3) as N3.
  pose proof (merge _ _ H _ _ _ _ _ T N3 M4) as N4.
  pose proof (merge _ _ H _ _ _ _ _ U N4 M5) as N5.
  pose proof (merge _ _ H _ _ _ _ _ V N5 M6) as N6.
  rewrite (MatchFtqBus.same d st _ _ _ (NpcDeepDecode.masked _ _ H _ _ _ _ true Y N6 X)).

  - change ((Z.lor (Z.lor (Z.lor (Z.lor (Z.lor (Z.lor 0 0) (val st (fmt2 q))) 0) 0) 0) 0) = NpcNextIndirect.immediate (insn st q)).
    rewrite ?Z.lor_0_l,?Z.lor_0_r. apply NpcDeepFormats.indirect.

Qed.
Lemma fields d st i : observed d st -> (i<8)%nat ->
 let x:=StqFastTypePins.port i in let q:=queue x in code st q=3 -> accepts st q=true ->
 word st (id (NpcDeepDecode.imm (NpcDeepPins.pin i))) = NpcNextIndirect.immediate (insn st q) /\
 word st (id (GprOpPins.f3 (GprOpPins.pin i)))=pick st 3 (t q 43 23).
Proof.
 intros H I x q K Accepted.
 destruct (StqFastTypePins.each _ I) as (Q & T & A & D & _).
 fold x q in Q,T,A,D.
 destruct (NpcDeepVector.vector _ _ H _ Q _ T) as (z & P & O).
 destruct (wires _ I) as [L0 M0].
 fold x q in L0,M0,O. rewrite K in O. specialize (O L0). rewrite M0 in O.
 pose proof (MatchFtqBus.same _ _ _ _ _ P) as E.
 assert (U:atwidth (root (bits x)) 22).
 { destruct (bits x);cbn [tree root] in T |- *;
   [|destruct T as (_ & _ & _ & T)|destruct T as [_ [_ T]]];exact (width_of _ _ _ T). }
 assert (V:PhysicalGuard.read d st (id (valid x)) (accepts st q)).
 { destruct (good_tap d st H 1 (t q 43 10) ltac:(lia)
      ltac:(split;[exact Q|cbn [t offset size];lia])) as [K0 R].
   apply (compute _ _ H _ _ _ _ _ _ A). fold q.
   unfold ev,RV.resize,RV.cast,accepts in *. cbn [evalExpr sfbits]. rewrite R.
   destruct (bool1 _ K0) as [b Z]. rewrite Z. destruct b;reflexivity. }

 rewrite Accepted in V. assert (Obs:observe (word st (id (root (bits x))))=observe 753668) by now rewrite E.
 split;[exact (decode _ _ H _ _ _ _ (NpcDeepPins.verify _ I) Q U Obs V)|].
 pose proof (selected_value _ _ H _ _ 10 U Obs ltac:(lia)) as Fn.
 set (p:=GprOpPins.pin i).
 destruct (GprOpPins.verified _ I) as (_ & Pc & Iw & Sel & F3 & F7).
 fold p x q in Pc,Iw,Sel,F3,F7.
 destruct (GprPositiveOp.piece_value _ _ H _ Q 23 3 ltac:(lia) ltac:(lia) ltac:(lia)) as [N3 E3].
 set (a:=pick st 3 (t q 43 23)). assert (N:0<=a<2^3) by exact N3.
 assert (Sel3:rd d st (id (GprOpPins.muxed p))=value 3 a).
 { apply (compute _ _ H _ _ _ _ _ _ Sel).
   apply Pack.resize_same;[lia|exact N|]. unfold ev. cbn [evalExpr]. unfold ev in Fn,E3.
   rewrite Fn,E3. reflexivity. }
 refine (MatchFtqBus.same d st _ 3 a (conj N _)).
 apply (compute _ _ H _ _ _ _ _ _ F3).
 apply Pack.resize_same;[lia|exact N|]. unfold ev,band,GprOpPins.repeat3,op,node,join,RV.cast.
 cbn [evalExpr sfbits]. unfold rd in Sel3. unfold PhysicalGuard.read in V. rewrite Sel3,V.
 change (value 3 (Z.land (a mod 2^3 mod 2^3) (Z.ones 3))=value 3 a).
 now rewrite Z.land_ones,!Z.mod_mod,(Z.mod_small _ _ N) by lia.
Qed.
End PipelineLoadAgRaw.
