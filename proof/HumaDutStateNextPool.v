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
Module StateNextPool.
Import Frame NativeStore Bus MatchTree MatchExtract StateNextSeedRows.
Fixpoint decode (e:RV.expr) (i n:nat) : tree :=
 match e with
 | VExprId k => Field 7 (Tap k 7 None 427 (562+i))
 | VExprBinOp VBinBOr (VExprBinOp VBinShl (VExprCast _ l) _) r =>
   Cat (decode l (i+Nat.div2 n)%nat (Nat.div2 n)) (decode r i (Nat.div2 n))
 |_=>Zero 0 end.
Definition tree8 := Eval vm_compute in decode raw 0 128.
Lemma layout: well tree8.
Proof. apply (MatchExtract.checked [427%nat]);vm_compute;reflexivity. Qed.
Lemma encoding:expr tree8=raw.
Proof. vm_compute;reflexivity. Qed.
Lemma width:width_of_tree tree8=896.
Proof. reflexivity. Qed.
Definition ps:=[388;389;420;427]%nat.
Definition names rs n :=
 match get rs 427 (562+n) with
 | Some (RV.Eqn k _ _ _ (VExprBinOp _ (VExprCast _ (VExprCond (VExprId a) (VExprId b) _)) _))=>(k,a,b)
 |_ => (0,0,0) end.
Definition fields := Eval vm_compute in map (names (pages ps)) (seq 0 128).
Definition pins j:=nth (Z.to_nat j) fields (0,0,0).
Definition dest j:=fst (fst (pins j)).
Definition enable j:=snd (fst (pins j)).
Definition update j:=snd (pins j).
Definition en j:= Tap (enable j) 1 None (if j<?76 then 388 else 389)
   (Z.to_nat (if j<?76 then 387+2*j else 2*(j-76))).
Definition tag j:=Tap (update j) 7 None 420 (525+Z.to_nat j).
Definition written j:=VExprCond (node (enable j)) (node (update j)) (node (StateNextArray.entry j)).
Definition verify rs n :=
 let j:=Z.of_nat n in
 tap_ok rs 1 (en j)&&tap_ok rs 7 (tag j)&&
 match seek tree8 (j*7) 7,get rs 427 (562+n) with
 |Some (a,0),Some (RV.Eqn k w false None y)=>
  (a=?dest j)&&(k=?dest j)&&(w=?7)&&ExDivShape.same y (RV.resize 7 (written j))
 |_,_=>false end.
Lemma cert:forallb (verify (pages ps)) (seq 0 128)=true.
Proof. vm_compute;reflexivity. Qed.
End StateNextPool.
