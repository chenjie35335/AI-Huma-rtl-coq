From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From Huma Require Import HumaDutEdge.

From Huma Require Import HumaDutLoadCore.
Import LoadLogic.

From Huma Require Import HumaDutMatchFront.
Import MatchFront.

From Huma Require Import HumaDutMatchPipeEdge.

Import MatchPipeEdge.
From Huma Require Import HumaDutRobDoneTally.

From Huma Require Import HumaDutNpcDeepJalIbAgeCommit.
Import NpcDeepJalIbAgeCommit.

From Huma Require Import HumaDutRobDoneSpan HumaDutRobDonePhysical HumaDutRobDoneCursor
 HumaDutRobDoneOccupancy HumaDutRobDoneProgress.

From Huma Require Import HumaDutNpcDeepJalIbAgePrefix HumaDutRobDoneCapacity HumaDutRobDoneRecovery
 HumaDutNpcDeepLifeWindow HumaDutRobDoneOrigin.

From Huma Require Import HumaDutNpcDeepJalIbAgeKeep HumaDutRobDoneBase.
Module NpcDeepJalIbAgeShift.
Import NpcDeepJalIbAgeKeep NpcDeepJalIbAgePrefix.
Lemma split_tally f x y :
 RobTally.tally f (x+y)=RobTally.tally f x+RobTally.tally (fun i=>f (x+i)%nat) y.
Proof.
 induction y as [|y IH];[rewrite Nat.add_0_r;cbn;lia|].
 rewrite Nat.add_succ_r. cbn [RobTally.tally]. rewrite IH;lia.
Qed.
Lemma carry init env s j x i:
 DutTrace.legal init env s (S j) -> NpcDeepLifeWindow.running env s j ->
 let st:=cycle s j in let next:=cycle s (S j) in
 x<=Done.count st -> (flag st 57664=true -> x<=RobRecover.offset st) ->
 Z.of_nat i<x-RobOccupancy.used st ->
 last next i=last st (RobSpan.count st+i).
Proof.
 intros L R st nxt X D I.
 destruct (NpcDeepLifeWindow.next init env s j L R) as (B&A&M&_).
 change (fst (s j)) with st in B,A,M. change (fst (s (S j))) with nxt in M. unfold RobCapacity.valid in B. unfold RobCapacity.bounded in A.
 set (n:=RobPhysical.index nxt i).
 assert (E:n=RobPhysical.index st (RobSpan.count st+i)).
 { apply Nat2Z.inj. unfold n. rewrite !RobProgress.index,(RobOrigin.move _ _ _ M),Nat2Z.inj_add. reflexivity. }
 assert (N:(n<128)%nat).
 { apply Nat2Z.inj_lt. unfold n. rewrite RobProgress.index.
   exact (proj2 (Z.mod_pos_bound (RobCursor.head nxt+Z.of_nat i) 128 ltac:(lia))). }
 set (y:=RobOccupancy.used st + Z.of_nat i).
 assert (Y:0<=y<Done.count st) by (unfold y;lia).
 assert (T:RobProgress.address st y=Z.of_nat n).
 { unfold n. rewrite RobProgress.index,(RobOrigin.move _ _ _ M). reflexivity. }
 assert (Q:(0<j)%nat) by (destruct j;[destruct R as [P _];rewrite (begin_reset _ _ _ _ L) in P;discriminate|lia]).
 pose proof (NpcDeepLifeWindow.occupied _ _ _ _ n L Q (ex_intro _ y (conj Y T)) N) as O.
 unfold last. rewrite <-E. apply (keep _ _ _ _ _ L N (proj1 R) O).
 intros J K. specialize (D J). unfold RobRecover.offset in D. change (cycle s j) with st in K. rewrite K,<-T in D.
 unfold RobProgress.address in D.
 rewrite Zminus_mod_idemp_l in D by lia.
 replace (RobCursor.head st+y-RobCursor.head st) with y in D by lia.
 rewrite Z.mod_small in D by lia. unfold y in *;lia.
Qed.
Theorem shift init env s j x:
 DutTrace.legal init env s (S j) -> NpcDeepLifeWindow.running env s j ->
 let st:=cycle s j in let next:=cycle s (S j) in
 RobOccupancy.used st<=x<=Done.count st -> (flag st 57664=true -> x<=RobRecover.offset st) ->
 ends st x=pop st+ends next (x-RobOccupancy.used st).
Proof.
 intros L R st nxt [U X] D.
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct (Frame.at_edge _ _ _ _ P) as [d H].
 assert (V:RobCursor.valid st) by (destruct j;[destruct R as [F _];rewrite (begin_reset _ _ _ _ L) in F;discriminate|exact (RobCursor.on_trace _ _ _ _ P)]).
 rewrite (released d st H V). unfold ends,RobOccupancy.used in *.
 replace (Z.to_nat x) with (RobSpan.count st+Z.to_nat (x-Z.of_nat (RobSpan.count st)))%nat by lia.
 rewrite split_tally,Nat2Z.id. f_equal. symmetry. apply tally_equal. intros i I.
 exact (carry _ _ _ _ x i L R X D ltac:(unfold RobOccupancy.used;fold st;lia)).
Qed.
End NpcDeepJalIbAgeShift.
