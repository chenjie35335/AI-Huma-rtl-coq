From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaNative HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutLoadCore HumaDutReadZero.
Import Bus LoadLogic ReadZero.

From Huma Require Import HumaDutMatchFtqLogic.
From Huma Require Import HumaDutTrapLogic.

From Huma Require Import HumaDutGprPositiveBit.

From Huma Require Import HumaDutNpcDeepVector HumaDutStqFastTypeTree HumaDutStqFastTypePins
 HumaDutStqFastTypeGate.
From Huma Require Import HumaDutStqFastTypeQBWakeFlow HumaDutStqFastTypeEval HumaDutMatchFtqLogic.
Module StqFastTypeQBWakeRaw.
Import ReadZero NpcDeepVector StqFastTypeTree StqFastTypeGate StqFastTypeEval.
Record point:=R { base:link; allowed:link; system_:link; sys:link; arg:link }.
Definition points:=[R (L 134801 506 148) (L 134797 407 11) (L 134793 403 425) (L 132832 394 16) (L 133112 400 63);
R (L 137288 506 172) (L 137287 407 35) (L 137286 403 459) (L 135364 394 78) (L 135612 400 103);
R (L 139808 506 196) (L 139800 407 59) (L 139790 403 493) (L 137906 394 140) (L 138094 401 33);
R (L 142327 506 220) (L 142323 407 83) (L 142320 403 527) (L 140445 394 202) (L 140626 401 73);
R (L 144880 506 244) (L 144879 407 107) (L 144877 403 561) (L 142942 394 264) (L 143146 401 113);
R (L 147405 506 268) (L 147397 407 131) (L 147394 404 25) (L 145427 394 326) (L 145703 401 153);
R (L 149901 507 20) (L 149898 407 155) (L 149897 404 59) (L 147958 394 388) (L 148203 401 193);
R (L 152394 507 44) (L 152387 407 179) (L 152384 404 93) (L 150478 394 450) (L 150689 401 233)].
Definition row i:=nth i points (hd (R (L 0 0 0) (L 0 0 0) (L 0 0 0) (L 0 0 0) (L 0 0 0)) points).
Lemma circuit i : (i<8)%nat -> let x:=StqFastTypePins.port i in let p:=row i in
 drives (StqFastTypeQBWakeFlow.pin i) 1 (band (op (base p)) (op (valid x))) /\
 drives (base p) 1 (band (tap_expr 1 (t (root (bits x)) 22 14)) (op (allowed p))) /\
 drives (allowed p) 1 (VExprUniOp VUniNeg (RV.resize 1 (op (system_ p)))) /\
 drives (system_ p) 1 (band (op (sys p)) (op (arg p))) /\
 drives (sys p) 1 (test (queue x) 115) /\ atwidth (arg p) 1.
Proof. intro I. do 8 (destruct i;[vm_compute;repeat split|]);lia. Qed.
Lemma vector i : (i<8)%nat ->
 let v:=bits (StqFastTypePins.port i) in exact_at v 35=true /\ Z.testbit (eval_at v 35) 14=true.
Proof. intro I. do 8 (destruct i;[vm_compute;split;reflexivity|]);lia. Qed.
Lemma enabled d st i : observed d st -> (i<8)%nat ->
 word st (id (raw (StqFastTypePins.port i)))=6 ->
 word st (id (StqFastTypeQBWakeFlow.pin i))=1.
Proof.
 intros H I E1.
 set (x:=StqFastTypePins.port i) in *. set (q:=queue x). set (k:=code st q).
 pose proof (proj1 (StqFastTypeEval.typed _ _ _ H (StqFastTypePins.each _ I))) as Cl.
 fold x q k in Cl. rewrite E1 in Cl. symmetry in Cl.
 apply andb_prop in Cl as [J Acc]. apply Z.eqb_eq in J.
 destruct (StqFastTypePins.each _ I) as (Q & T & A & D & _).
 fold x q in Q,T,A,D.
 destruct (NpcDeepVector.vector _ _ H _ Q _ T) as (z & P & O).
 destruct (vector _ I) as [L0 M0].
 fold x in L0,M0. fold k in O. rewrite J in O. specialize (O L0).
 pose proof (MatchFtqBus.same _ _ _ _ _ P) as E.
 assert (U:atwidth (root (bits x)) 22).
 { destruct (bits x);cbn [tree root] in T |- *;
   [|destruct T as (_ & _ & _ & T)|destruct T as [_ [_ T]]];exact (width_of _ _ _ T). }
 assert (B:Z.testbit (word st (id (root (bits x)))) 14=true).
 { apply (f_equal (fun v=>Z.testbit v 14)) in O. cbv beta in O. unfold observe in O.
   rewrite Z.land_spec,M0 in O. rewrite E. change (Z.testbit z 14 && true=true) in O.
   now rewrite andb_true_r in O. }
 pose proof (GprPositiveBit.tap _ _ H _ 22 14 _ U ltac:(lia) ltac:(lia) B) as Y.
 destruct (circuit _ I) as (Mask&Base&Allow&Sys&Test&Arg). fold x q in Mask,Base,Test.
 assert (V:PhysicalGuard.read d st (id (valid x)) (accepts st q)).
 { destruct (good_tap d st H 1 (t q 43 10) ltac:(lia)
      ltac:(split;[exact Q|cbn [t offset size];lia])) as [K R].
   apply (compute _ _ H _ _ _ _ _ _ A). fold q.
   unfold ev,RV.resize,RV.cast,accepts in *. cbn [evalExpr sfbits]. rewrite R.
   destruct (bool1 _ K) as [b Z]. rewrite Z. destruct b;reflexivity. }
 rewrite Acc in V.
 assert (S0:PhysicalGuard.read d st (id (sys (row i))) false).
 { destruct (good_tap d st H 7 (t q 43 11) ltac:(lia)
      ltac:(split;[exact Q|cbn [t offset size];lia])) as [K R].
   change (pick st 7 (t q 43 11)=35) in J. rewrite J in R.
   apply (compute _ _ H _ _ _ _ _ _ Test). unfold test,ev,RV.resize,RV.cast. cbn [evalExpr sfbits].
   unfold ev in R. rewrite R. reflexivity. }
 pose proof (TrapLogic.band _ _ H _ _ _ _ _ false _ Sys S0 (tap_bit _ _ H _ _ _ Arg)) as Z.
 assert (AA:PhysicalGuard.read d st (id (allowed (row i))) true).
 { apply (compute _ _ H _ _ _ _ _ _ Allow). unfold ev,op,node,RV.resize,RV.cast. cbn [evalExpr]. unfold PhysicalGuard.read in Z. rewrite Z. reflexivity. }
 pose proof (TrapLogic.band _ _ H _ _ _ _ _ true true Base Y AA) as M.
 apply (MatchFtqBus.same d st _ 1 1). split;[lia|exact (TrapLogic.band _ _ H _ _ _ _ _ true true Mask M V)].
Qed.
End StqFastTypeQBWakeRaw.
