From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutGuard.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame.
Import Frame.
From Huma Require Import HumaDutBus.
Import Bus.

From Huma Require Import HumaDutReadZero.

From Huma Require Import HumaDutNpcDeepVector HumaDutStqFastTypeTree HumaDutStqFastTypePins
 HumaDutStqFastTypeGate HumaDutStqFastTypeEval HumaDutMatchFtqLogic.
From Huma Require Import HumaDutNpcDeepDecode HumaDutNpcDeepPins.

From Huma Require Import HumaDutMatchDecodeBus HumaDutMatchPipe HumaDutMatchExtract HumaDutStqWrite.
From Huma Require Import HumaDutGprOriginMatch.

From Huma Require Import HumaDutGprLastNormal HumaDutStqFastTypeTree HumaDutStqFastTypePins.

From Huma Require Import HumaDutPipelineFault.
From Huma Require Import HumaDutCsrPathFlow.

From Huma Require Import HumaDutTrace HumaDutNpcDeepFormats HumaDutNpcDeepStaTlbDispDecode HumaDutStqFastTypeQIssue
 HumaDutStqFastTypeReplay HumaDutStqFastTypeQOrigin HumaDutEdge.
Module NpcDeepStaTlbDispSent.
Import ReadZero NpcDeepVector StqFastTypeTree StqFastTypeGate StqFastTypeEval NpcDeepStaTlbDispDecode.
Lemma raw_wire d st i:observed d st -> (i<8)%nat ->
 let x:=StqFastTypePins.port i in let q:=queue x in
 code st q=35 -> accepts st q=true ->
 word st (id (NpcDeepDecode.imm (NpcDeepPins.pin i)))=displacement (NpcDeepFormats.insn st q).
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

 rewrite Accepted in V.
 exact (decode _ _ H _ _ _ _ (NpcDeepPins.verify _ I) Q U (eq_trans (f_equal observe E) O) V).
Qed.
Import MatchPipe MatchDecodeBus MatchExtract CsrPathFlow.
Definition safe x v f:=x mod 128=35 -> f=0 -> v=displacement x mod 2^32.
Lemma raw_ok d st i : observed d st -> (i<8)%nat ->
 safe (fst (fst (queued st i))) (slice st (single (CsrPathFlow.raw Imm i)) 32) (slice st (Loc (queue_key i) 10) 1).
Proof.
 intros H I. set (x:=fst (fst (queued st i))). unfold safe. intros Op V.
 destruct (GprLastNormal.ids _ I) as [Q P].
 set (r:=StqFastTypePins.port i) in *. set (q:=StqFastTypeTree.queue r) in *.
 assert (L:x=StqWrite.cut (word st (id q)) 11 32) by (rewrite Q;reflexivity).
 assert (A:x mod 128=code st q).
 { rewrite L. change (cut (word st (id q)) 11 32 mod 2^7=code st q).
   rewrite <- (StqWrite.cut_zero _ 7 ltac:(lia)).
   exact (nested _ 11 32 0 7 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)). }

 change (cut (word st (queue_key i)) 10 1=0) in V. rewrite <- Q in V.
 rewrite A in Op. pose proof (raw_wire d st i H I Op (proj2 (Z.eqb_eq _ _) V)) as Y.
 change (StqWrite.cut (word st (id (NpcDeepDecode.imm (NpcDeepPins.pin i)))) 0 32=displacement x mod 2^32).
 rewrite StqWrite.cut_zero by lia. rewrite Y,L. reflexivity.
Qed.
Lemma sent init env s j i:DutTrace.legal init env s (S j) -> (i<8)%nat ->
 StqFastTypeQOrigin.kind (fst(s(S j))) i=6 ->
 let z:=word (fst(s j)) (in_key i) in
 cut z 58 32=displacement (GprOriginMatch.insn z) mod 2^32.
Proof.
 intros L I K z. rewrite (StqFastTypeQIssue.rename _ _ _ _ _ L I) in K.
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 pose proof (proj1 (StqFastTypeReplay.sent _ _ _ _ _ P I)) as X.
 rewrite K,Z.eqb_refl in X. destruct (andb_prop _ _ (eq_sym X)) as [A B].
 exact (PipelineFault.sent (fun st l=>slice st (single (CsrPathFlow.raw Imm l)) 32)
   (db Imm) (rb Imm) (wb Imm) safe (fun X=>False_rect _ ltac:(discriminate X)) raw_ok
   (fun a b t k l=>latchD a b t k l Imm)
   (fun a b t k l=>latchR a b t k l Imm)
   (fun a b t k l=>dispatch a b t k l Imm) init env s j i P I
   (proj1 (Z.eqb_eq _ _) A) (proj1 (Z.eqb_eq _ _) B)).
Qed.
End NpcDeepStaTlbDispSent.
