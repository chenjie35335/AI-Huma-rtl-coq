From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaDutGuard.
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

From Huma Require Import HumaDutLoadCore.

From Huma Require Import HumaDutStqDataForward HumaDutStqDataMerge.
Import StqDataMerge StqDataForward.
From Huma Require Import HumaDutArbHistory.
From Huma Require Import HumaDutArbResults HumaDutWbRob HumaDutWbRobPacket HumaDutWbRobExclusive
 HumaDutStqDataTag.
Import LoadLogic.

From Huma Require Import HumaDutStqFastPath HumaDutStqFastTypeQBFwdRoute HumaDutStqFastHistory
 HumaDutStateNextProducer HumaDutCsrPathPendingSource HumaDutArbProducer
 HumaDutStqFastTypeQBDProducer.

From Huma Require Import HumaDutStqFastTypeQBFwdTime HumaDutStqFastTypeQBHeldGrant
 HumaDutStqFastTypeQBHeldWalk HumaDutStqFastTypeQBHeldData HumaDutStqFastGate
 HumaDutStqDataLive HumaDutWbRobCommit HumaDutArbInteger HumaDutArbReplay HumaDutStqDataPath HumaDutBus.

From Huma Require Import HumaDutStqFastTypeQBHeldTime HumaDutStqFastTypeQBHeldLocked
 HumaDutStqFastTypeQBHeldWideData HumaDutStqFastTypeQBHeldMul0 HumaDutStqFastTypeQBHeldMul2
 HumaDutStqFastTypeQBHeldDiv HumaDutExDiv HumaDutExDivWin HumaDutStqFastTypeQBHeldEnable
 HumaDutPrfEdge HumaDutEdge HumaDutStqDataMerge HumaDutExAluEnable HumaDutReadZero.
Module StqFastTypeQBHeldWideTime.
Import StqFastTypeQBFwdRoute StqFastHistory StqFastTypeQBFwdTime StqFastTypeQBHeldWalk StqFastGate StqDataPath Bus.
Import StqFastTypeQBHeldLocked StqFastTypeQBHeldTime.
(* The only release assumptions are that the observation includes the
   following cycle and that its branch recovery leaves this ALU alive. *)
Definition pressure (s:nat->IFF) k a t :=
 forall i,(4<=i<27)%nat -> StqDataMerge.hit (fst(s k)) a (feed i)=true ->
 ~priority (fst(s k)) i -> (S k<t)%nat /\ carried (fst(s(S k))) i.
Lemma prior s k a t : completion s k a t -> pressure s k a t.
Proof.
 intros C i I G N. destruct (C i I G) as (q&Y&P&_&Q).
 assert (B:(k<q)%nat) by (destruct (Nat.eq_dec k q) as [->|];[contradiction|lia]).
 split;[lia|]. destruct (Q k ltac:(lia)) as [_ A].
 do 26 (destruct i as [|i];[first [contradiction|exact (proj2 (proj2 A))]|]).
 destruct i;contradiction.
Qed.
Lemma retry init env s k i a :
 DutTrace.legal init env s (S (S k)) -> ready env s k (S (S k)) ->
 StqDataMerge.hit (fst(s k)) a (feed i)=true -> ~priority (fst(s k)) i ->
 carried (fst(s(S k))) i ->
 priority (fst(s(S k))) i /\ StqFastTypeQBHeldData.same (fst(s k)) (fst(s(S k))) i a.
Proof.
 intros L R G N C. destruct (R k ltac:(lia)) as [M _]. destruct (R (S k) ltac:(lia)) as [Y Z].
 pose proof (DutEdge.previous _ _ _ _ L) as Q.
 pose proof (PrfEdge.running _ _ _ _ Q M) as T.
 destruct (PrfEdge.running _ _ _ _ L Y) as (d&_&J&I&_).
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ Q)) as [e H].
 pose proof (guarded _ _ _ _ _ H Z N C G) as U.
 destruct i as [|i].
 { contradiction. }
 destruct i as [|i].
 { contradiction. }
 destruct i as [|i].
 { contradiction. }
 destruct i as [|i].
 { contradiction. }
 destruct i as [|i].
 { contradiction. }
 destruct i as [|i].
 { contradiction. }
 destruct i as [|i].
 { contradiction. }
 destruct i as [|i].
 { contradiction. }
 destruct i as [|i].
 { contradiction. }
 destruct i as [|i].
 { contradiction. }
 destruct i as [|i].
 { contradiction. }
 destruct i as [|i].
 { contradiction. }
 destruct i as [|i].
 { contradiction. }
 destruct i as [|i].
 { contradiction. }
 destruct i as [|i].
 { contradiction. }
 destruct i as [|i].
 { contradiction. }
 destruct i as [|i].
 { contradiction. }
 destruct i as [|i].
 { contradiction. }
 destruct i as [|i].
 { assert (W:flag (fst(s k)) 56890=true).
   { change (flag (fst(s k)) 56890<>false) in N. destruct (flag _ _);congruence. }
   destruct U as [F P]. split;[exact (StqFastTypeQBHeldDiv.free _ _ _ _ _ _ Q ExDiv.checked1 ExDivWin.checked1 W)|].
   exact (StqFastTypeQBHeldWideData.retry3 _ _ _ T d J I F P W G). }
 destruct i as [|i].
 { contradiction. }
 destruct i as [|i].
 { assert (W:flag (fst(s k)) 56756=true).
   { change (flag (fst(s k)) 56756<>false) in N. destruct (flag _ _);congruence. }
   destruct U as [F P]. split;[exact (StqFastTypeQBHeldMul2.free _ _ _ _ Q M (grant20 _ _ _ H G) W)|].
   exact (StqFastTypeQBHeldWideData.retry2 _ _ _ T d J I F P W G). }
 destruct i as [|i].
 { contradiction. }
 destruct i as [|i].
 { assert (W:flag (fst(s k)) 56811=true).
   { change (flag (fst(s k)) 56811<>false) in N. destruct (flag _ _);congruence. }
   destruct U as [F P]. split;[exact (StqFastTypeQBHeldDiv.free _ _ _ _ _ _ Q ExDiv.checked0 ExDivWin.checked0 W)|].
   exact (StqFastTypeQBHeldWideData.retry1 _ _ _ T d J I F P W G). }
 destruct i as [|i].
 { contradiction. }
 destruct i as [|i].
 { contradiction. }
 destruct i as [|i].
 { assert (W:flag (fst(s k)) 56672=true).
   { change (flag (fst(s k)) 56672<>false) in N. destruct (flag _ _);congruence. }
   destruct U as [F P]. split;[exact (StqFastTypeQBHeldMul0.free _ _ _ _ Q M (grant25 _ _ _ H G) W)|].
   exact (StqFastTypeQBHeldWideData.retry0 _ _ _ T d J I F P W G). }
 destruct i;contradiction.
Qed.
Theorem replay init env s k a t c :
 DutTrace.legal init env s t -> a<>0 -> ready env s k t -> active s k t ->
 (k<t)%nat -> once s k a t -> pressure s k a t ->
 In c live_producers -> StqDataMerge.hit (fst(s k)) a c=true ->
 StqDataMerge.read (fst(s k)) 32 (StqDataPath.x c) = ArbReplay.replay s a t.
Proof.
 intros L NZ R A K0 O W M G.
 apply In_nth with (d:=Producer None (Tap 0 1 None 0 0) None) in M as [i [N E]].
 change (feed i=c) in E. subst c. change (i<27)%nat in N.
 assert (B:(4<=i)%nat).
 { do 4 (destruct i as [|i];[discriminate G|]). lia. }
 assert (X0:exists q,(k<=q<t)%nat /\ priority (fst(s q)) i /\
    StqFastTypeQBHeldData.same (fst(s k)) (fst(s q)) i a).
 { destruct (decide (fst(s k)) i) as [P|D].
   - exists k. split;[lia|exact (conj P (conj G eq_refl))].
   - destruct (W i ltac:(lia) G D) as [I U]. exists (S k). split;[lia|].
     exact (retry _ _ _ _ _ _ (StqDataTag.prefix _ _ _ _ (S(S k)) L ltac:(lia))
       (fun p Y=> R p ltac:(lia)) G D U). }
 destruct X0 as (q&Y&P&H&T).
 destruct (R q Y) as [U F].
 pose proof (StqDataTag.prefix _ _ _ _ q L ltac:(lia)) as Q.
 destruct (Frame.at_edge _ _ _ _ Q) as [d D].
 pose proof (StqFastTypeQBHeldGrant.arrive _ _ _ _ D
  (WbRobCommit.running _ _ _ _ Q U) F N P H) as J.
 assert (X:fast (fst(s q)) a=true).
 { apply existsb_exists. exists (feed i). split;[apply nth_In;exact N|exact H]. }
 pose proof (next _ _ _ _ _ O Y X (occupied _ _ _ _ D J H)) as V.
 pose proof (immediate _ _ _ _ _ _ _ L (proj2 Y) NZ V X J H) as I.
 rewrite <-T. symmetry. exact (StqFastHistory.value _ _ _ _ _ _ _ L (proj2 Y)
  (fun n K => A n ltac:(lia)) I H).
Qed.

End StqFastTypeQBHeldWideTime.
