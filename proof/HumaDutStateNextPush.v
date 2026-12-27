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
Module StateNextPush.
Import Frame NativeStore Bus MatchExtract StateNextPool.
Definition pages_used:=[123;128;357;358;383;384;386;387;388;389]%nat.
Definition addr i:=213507+Z.of_nat i.
Definition release i:=nth i [183886;184129;184490;184779;185083;185435;185731;186019] 0.
Definition cmp_row i n:=(if Nat.eqb i 0 then (128,340+n) else (384,170+128*i+n))%nat.
Definition hit_row i n:=(if Nat.eqb i 0 then (358,224+n) else
 let x:=152+128*i+n in if Nat.ltb x 956 then (386,x) else (387,x-956))%nat.
Definition lhs rs (pos:nat*nat):=match get rs (fst pos) (snd pos) with Some e=>RV.lhs e|None=>0 end.
Definition matrix := Eval vm_compute in let rs:=pages pages_used in
 map (fun n=>map (fun i=>(lhs rs (cmp_row i n),lhs rs (hit_row i n))) (seq 0 8)) (seq 0 128).
Definition tags j i :=nth i (nth (Z.to_nat j) matrix []) (0,0).
Definition cmp j i:=fst (tags j i).
Definition hit j i:=snd (tags j i).
Definition keytap i:=Tap (addr i) 7 None (if Nat.eqb i 0 then 123 else 383)
   (if Nat.eqb i 0 then 525 else 768+i).
Definition reltap i:=Tap (release i) 1 None 357 (322+i).
Definition line rs pos k y:=ExLoadAgCheck.lineb (get rs) (Stq.Pin k (fst pos) (snd pos)) 1 false y.
Definition iszero rs pos k a:=match get rs (fst pos) (snd pos) with
 | Some (RV.Eqn v w false None (VExprBinOp VBinBAnd (VExprCast m (VExprUniOp VUniNot (VExprId z))) u))=>
 (k=?v)&&(w=?1)&&(a=?z)&&ExDivShape.same m (RV.num 1)&&ExDivShape.same u (RV.lit 1 1)
 |_=>false end.
Definition comparison j i:=if j=?0 then VExprUniOp VUniNot (node (addr i))
 else VExprBinOp VBinEq (node (addr i)) (RV.lit 7 j).
Definition check_lane rs j i:=
 let p:=cmp_row i (Z.to_nat j) in let r:=hit_row i (Z.to_nat j) in
 tap_ok rs 7 (keytap i)&&tap_ok rs 1 (reltap i)&&
 (if j=?0 then iszero rs p (cmp j i) (addr i) else line rs p (cmp j i) (comparison j i))&&
 line rs r (hit j i) (VExprBinOp VBinBAnd (node (release i)) (node (cmp j i))).
Definition two j n:=join 2 1 (node (hit j n)) (node (hit j (S n))).
Definition vector j:=join 8 4 (join 4 2 (two j 0) (two j 2)) (join 4 2 (two j 4) (two j 6)).
Definition check_slot rs n:=
 let j:=Z.of_nat n in forallb (check_lane rs j) (seq 0 8)&&
 line rs (page (en j),index (en j)) (enable j) (VExprUniOp VUniOr (vector j)).
Lemma cert:forallb (check_slot (pages pages_used)) (seq 0 128)=true.
Proof. vm_compute;reflexivity. Qed.
End StateNextPush.
