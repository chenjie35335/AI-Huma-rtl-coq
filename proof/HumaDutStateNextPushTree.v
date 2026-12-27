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
Local Open Scope Z_scope.
From Huma Require Import HumaDutExDivZero HumaDutExDivShape.
From Huma Require Import HumaDutResetZero.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutBus.
From Huma Require Import HumaDutResetEval HumaDutResetRows HumaDutInitialBoot HumaDutEdge HumaDutExDivTrace HumaDutLoadCore.
From Huma Require Import HumaDutStateNextSeedRows HumaDutStateNextArray HumaDutStateNextWindow
 HumaDutStateNextDepth HumaDutStateNextReuse HumaDutResetPropagate HumaDutPack
 HumaDutRobDoneHead HumaDutRobDoneCursor HumaDutEdgeRetire.
From Huma Require Import HumaDutMatchTree HumaDutMatchExtract HumaDutStateNextSeed.
From Huma Require Import HumaDutStateNextPool HumaDutSelect HumaDutStqWrite.
From Huma Require Import HumaDutExLoadAgCheck HumaDutStq.
From Huma Require Import HumaDutStateNextPush HumaDutReadRoute.
From Huma Require Import HumaDutStateNextPushGate HumaDutStateNextPriority HumaDutStateNextCondition
 HumaDutStateNextStep LatestVisibleWrite HumaDutStateNextPoolHistory.
From Huma Require Import HumaDutStateNextPushEnable HumaDutRobDoneBase HumaDutRobDoneTally
 HumaDutRobDoneEnqueue.
From Huma Require Import HumaDutStateNextPushIndex.
From Huma Require Import HumaDutReadZero HumaDutStateNextMap HumaDutDest.
Module StateNextPushTree.
Import Frame NativeStore Bus StateNextPush StateNextPool MatchExtract ReadZero StateNextMap.
Definition ps:=[388;389;391;392;393;395;396;397;398;399;403;406;411;415;417;418;420]%nat.
Definition inv_pos n:=(if Nat.ltb n 77 then (388,386+2*n) else (389,1+2*(n-77)))%nat.
Definition low_pos n:=(if Nat.ltb n 75 then (392,877+n) else (393,n-75))%nat.
Definition mask_pos n i:=
 let m:=(8*n+i)%nat in
 (if Nat.ltb m 28 then (395,570+m) else (396+(m-28)/262,(m-28) mod 262))%nat.
Definition join_pos n i:=(nth i [403;406;411;415;417;418;420] 0,nth i [225;509;548;713;47;663;525] 0+n)%nat.
Definition pin rs p:=(lhs rs p,Z.of_nat (fst p),Z.of_nat (snd p)).
Definition matrix := Eval vm_compute in let rs:=pages ps in
 map (fun n=>[pin rs (inv_pos n);pin rs (391%nat,(507+n)%nat);pin rs (low_pos n)]++
 map (fun i=>pin rs (mask_pos n i)) (seq 0 8)++map (fun i=>pin rs (join_pos n i)) (seq 0 7)) (seq 0 128).
Definition item j i:=let z:=nth i (nth (Z.to_nat j) matrix []) (0,0,0) in L (fst (fst z)) (Z.to_nat (snd (fst z))) (Z.to_nat (snd z)).
Definition inv j:=item j 0.
Definition inc j:=item j 1.
Definition lo j:=item j 2.
Definition part j i:=item j (3+i).
Definition result j i:=match i with O=>part j 0|S n=>item j (11+n) end.
Definition old i:=Tap (Dest.row i) 147 (Some 88) 217 (42+i).
Definition choose j i:=t (lo j) 8 (Z.of_nat i).
Definition masked j i:=land (tap_expr 7 (old (7-i))) (spread (tap_expr 1 (choose j i))).
Definition merge j i:=lor (op (result j i)) (op (part j (S i))).
Definition inverse j:=VExprUniOp VUniNeg (RV.resize 8 (vector j)).
Definition increment j:=VExprBinOp VBinAdd (op (inv j)) (RV.lit 8 1).
Definition lowest j:=land (vector j) (op (inc j)).
Definition test_inv rs l j:=match get rs (page l) (idx l) with
 |Some (RV.Eqn k w false None (VExprBinOp VBinBAnd (VExprCast m (VExprUniOp VUniNeg y)) z))=>
 (k=?id l)&&(w=?8)&&ExDivShape.same m (RV.num 8)&&ExDivShape.same z (RV.lit 8 255)&&ExDivShape.same y (RV.resize 8 (vector j))
 |_=>false end.
Definition line rs l w y:=ExLoadAgCheck.lineb (get rs) (Stq.Pin (id l) (page l) (idx l)) w false y.
Definition valid rs n:=let j:=Z.of_nat n in
 test_inv rs (inv j) j &&
 StateNextPushIndex.matches rs (page (inc j), idx (inc j)) (id (inc j)) 8 (op (inv j)) (RV.lit 8 1) &&
 line rs (lo j) 8 (lowest j) &&
 forallb (fun i=>line rs (part j i) 7 (masked j i)) (seq 0 8) &&
 forallb (fun i=>line rs (result j (S i)) 7 (merge j i)) (seq 0 7) &&
 (id (result j 7)=?update j).
Lemma checked: forallb (valid (pages ps)) (seq 0 128)=true.
Proof. vm_compute;reflexivity. Qed.
End StateNextPushTree.
