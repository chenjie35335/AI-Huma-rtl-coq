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
From Huma Require Import HumaDutNpcDeepGate HumaDutNpcDeepRelay HumaDutExMulMask.
From Huma Require Import HumaDutNpcDeepPacket.
From Huma Require Import HumaDutNpcDeepPartWinner HumaDutNpcDeepJointOther HumaDutNpcNextLowTable HumaDutNpcNextGates
 HumaDutNpcNextOther HumaDutWbRob HumaDutWbRobSelect HumaDutWbRobLanes HumaDutWbRobLoadRows HumaDutWbRobLoadFire
 HumaDutWbRobRest HumaDutWbRobEdge HumaDutNpcDeepJointIsolation HumaDutNpcNextPending.
From Huma Require Import HumaDutNpcDeepPartLoad HumaDutExLoadMux HumaDutExLoadPaths
 HumaDutSqNextSignals HumaDutSqNextMonitors HumaDutLdOwnerLive HumaDutLdOwnerRead HumaDutLdOwnerUnique
 HumaDutLdOwnerHistory HumaDutSqNextUpdate HumaDutSqNextAlloc HumaDutSqNextDispatch HumaDutNpcNextDispatch
 HumaDutNpcNextExpect HumaDutNpcDeepJointSilent.
From Huma Require Import HumaDutNpcDeepPartSource HumaDutStqFastTypeScShift HumaDutStqFastTypeScBank.
From Huma Require Import HumaDutNpcDeepPartSelect HumaDutNpcDeepPartPeek HumaDutNpcDeepPartSC
 HumaDutStq HumaDutStqFastTypeQIdentity HumaDutStqFastTypeQRWindow HumaDutStqFastTypeQRing.
From Huma Require Import HumaDutNpcDeepPartMux HumaDutNpcDeepLdBrLive HumaDutNpcDeepLdWindow
 HumaDutNpcDeepLdSeed HumaDutLdOwnerJoined HumaDutSqNextOwnership HumaDutSqNextGeneration
 HumaDutSqNextUpdate HumaDutLdOwnerRead HumaDutLdOwnerUnique HumaDutSqNextDispatch HumaDutNpcNextLife.
Module NpcDeepLdStore.
Import ReadZero NpcDeepPartSelect StqFastTypeScShift NpcDeepPartMux.
Theorem source init env s j n : DutTrace.legal init env s j -> (0<j)%nat ->
 let st:=fst(s j) in StqFastTypeQRWindow.window st ->
 NpcNextDispatch.ty st n mod 32<>6 -> ~NpcDeepPartSource.read_sc st n.
Proof.
 intros L J st W B (c&I&_&A&D).
 assert (Y:exists i p,(i<4)%nat /\ attached c i p).
 { assert (H0: exists x, In x (List.combine (seq O 4) paths) /\ attached c (fst x) (snd x)).
   { revert I. pose proof table as K. induction K as [|a b u v P K IH];[contradiction|].
     intros [E|E];[subst a;exists b;split;[now left|exact P]|destruct (IH E) as (z&M&G);exists z;split;[now right|exact G]]. }
   destruct H0 as [[i p] [M G]]. pose proof (in_combine_l _ _ _ _ M) as Z. apply in_seq in Z.
   exists i,p. split;[lia|exact G]. }
 destruct Y as (i&p&N&U&V&T&R&X&F&K).
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 rewrite X in A. destruct (proj2 (proj2 (zero d st H _ _ U (zero d st H _ _ V
   (zero d st H _ _ T (primary d st H _ R))))) A) as [M E].
 pose proof (NpcDeepPartPeek.tag _ _ _ _ _ L N) as Eq. fold st in Eq. rewrite K,Eq,F,E in D.
 destruct (NpcDeepPartSC.selected _ _ _ _ L J M) as [P Q].
 destruct (W _ P Q) as (x&X0&C&Z&_).
 change (StqFastTypeQIdentity.stored st (target st)=Z.of_nat n) in D.
 unfold StqFastTypeQRing.store,StqFastTypeQRing.row,StqFastTypeQRing.idx in C.
 fold st in Z. rewrite <-Z,D,Nat2Z.id in C. apply B. now apply Z.eqb_eq.
Qed.

Import NpcDeepLdWindow WbRobRetained.
Theorem excluded init env s t q n:
 DutTrace.legal init env s (S t) -> (0<t)%nat ->
 0<=q<64 -> active s t q -> present s q t=true -> LdOwnerRead.index (fst(s t)) q=Z.of_nat n ->
 StqFastTypeQRWindow.window (fst(s t)) -> ~NpcDeepPartSource.read_sc (fst(s t)) n.
Proof.
 intros L T Q O B X W. pose proof (DutEdge.previous _ _ _ _ L) as P.
 apply (source _ _ _ _ _ P T W).
 destruct (NpcDeepLdBrLive.previous_generation _ _ _ _ q t n L ltac:(lia) Q O B X) as (k&V&_&U).
 pose proof (proj1 (allocation _ _ _ _ _ _ _ P Q V X)) as N.
 assert (A:(n mod 8<8)%nat) by (apply Nat.mod_upper_bound;lia).
 assert (D:(n/8<16)%nat) by (apply Nat.div_lt_upper_bound;lia).
 assert (I:(8*(n/8)+n mod 8=n)%nat) by (symmetry;apply Nat.div_mod;lia).
 rewrite <-I in X at 1.
 destruct (LdOwnerUnique.coallocated _ _ _ _ _ _ _ _ P Q A D (recent _ _ _ _ V) X) as [F Y].
 pose proof (prefix _ _ _ _ (S k) P (proj1 V)) as Z0.
 assert (J:SqNextGeneration.retained s (n mod 8) (n/8) (S k) t).
 { intros a M. unfold SqNextGeneration.keep. rewrite (NpcNextLife.fire _ _ N),(U a ltac:(lia)).
   rewrite andb_true_r. exact (NpcDeepLdSeed.reset _ _ _ _ _ (prefix _ _ _ _ (S a) P (proj2 M)) Q
       (proj1 (proj2 (proj2 (proj2 V)) a M))). }
 change (SqNextOwnership.owner (fst(s t)) (n mod 8) (n/8)<>6).
 rewrite (LdOwnerJoined.preserve_kind _ _ _ _ _ _ _ P (proj1 V) A D J).
 unfold SqNextOwnership.owner.
 rewrite (proj1 (SqNextDispatch.allocated _ _ _ _ _ _ Z0 A D (NpcDeepLdSeed.reset _ _ _ _ _ Z0 Q (proj1 (proj2 V))) F)).
 destruct Y as [-> | ->];discriminate.
Qed.
End NpcDeepLdStore.
