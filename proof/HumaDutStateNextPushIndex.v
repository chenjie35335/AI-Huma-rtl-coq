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
Module StateNextPushIndex.
Import Frame NativeStore Bus LoadLogic StateNextPush StateNextPushGate MatchExtract.
Definition ps:=[0;16;67;102;107;113;117;120;358;359;360;365;378;380;381;123;383]%nat.
Definition sum_key i n:=203085+8*Z.of_nat i+Z.of_nat n.
Definition partial i n:=match n with O=>RV.lit 4 0|S t=>node (sum_key i t) end.
Definition term i n:=if Nat.ltb n i then join 4 1 (RV.lit 3 0) (node (release n)) else RV.lit 4 0.
Definition add i n:=VExprBinOp VBinAdd (partial i n) (term i n).
Definition where_sum i n :=
 if Nat.eqb i 0 then (nth n [0;16;67;102;107;113;117;120] 0,nth n [481;640;392;716;121;77;533;236] 0)%nat
 else (nth n [358;359;360;360;365;378;380;381] 0,nth n [215;107;106;538;139;39;225;600] 0+i)%nat.
Definition pos i:=if Nat.eqb i 0 then (123,525)%nat else (383,768+i)%nat.
Definition pointer i:=if Nat.eqb i 8 then 218443 else addr i.
Definition advance i:=VExprBinOp VBinAdd (node 256300) (join 7 4 (RV.lit 3 0) (partial i 8)).
Definition matches rs p k w a b:=match get rs (fst p) (snd p) with
 | Some (RV.Eqn j u false None (VExprBinOp VBinBAnd (VExprCast m (VExprBinOp VBinAdd x y)) z))=>
 (k=?j)&&(w=?u)&&ExDivShape.same m (RV.num w)&&ExDivShape.same z (RV.lit w (2^w-1))&&
 ExDivShape.same x a && ExDivShape.same y b
 |_=>false end.
Lemma matches_ok rs p k w a b:matches rs p k w a b=true ->
 get rs (fst p) (snd p)=Some (assignment k w (VExprBinOp VBinAdd a b)).
Proof.
 unfold matches. destruct (get _ _ _) as [[j u [] [r|] e]|];try discriminate.
 destruct e as [| | | | | | | | | | | | | |op g z| |];try discriminate.
 destruct op;try discriminate. destruct g as [| | | | | | | | | | |m h| | | | |];try discriminate.
 destruct h as [| | | | | | | | | | | | | |o x y| |];try discriminate.
 destruct o;try discriminate. rewrite !andb_true_iff,!Z.eqb_eq.
 intros [[[[[-> ->] M] Z] X] Y]. apply ExDivShape.same_ok in M,Z,X,Y. now subst.
Qed.
Definition valid rs i :=
 forallb (fun n=>matches rs (where_sum i n) (sum_key i n) 4 (partial i n) (term i n)) (seq 0 8) &&
 matches rs (pos i) (pointer i) 7 (node 256300) (join 7 4 (RV.lit 3 0) (partial i 8)).
Lemma checked : forallb (valid (pages ps)) (seq 0 9)=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque pages get.
Lemma rows i : (i<=8)%nat ->
 (forall n,(n<8)%nat -> row_at cells (fst (where_sum i n)) (snd (where_sum i n))=
    Some (assignment (sum_key i n) 4 (add i n))) /\
 row_at cells (fst (pos i)) (snd (pos i))=Some (assignment (pointer i) 7 (advance i)).
Proof.
 intros I. pose proof (proj1 (forallb_forall _ _) checked i ltac:(apply in_seq;lia)) as C.
 unfold valid in C. apply andb_true_iff in C as [A B]. split.
 - intros n N. pose proof (proj1 (forallb_forall _ _) A n ltac:(apply in_seq;lia)) as T.
   exact (MatchExtract.lookup _ _ _ _ (matches_ok _ _ _ _ _ _ T)).
 - exact (MatchExtract.lookup _ _ _ _ (matches_ok _ _ _ _ _ _ B)).
Qed.
Definition frees st i := flag st (release i).
Definition rank st :=RobTally.tally (frees st).
End StateNextPushIndex.
