From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect HumaDutBus
  HumaDutInput HumaDutSlots HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2
  HumaDutSlotsBank3 HumaDutSlotsBank4 HumaDutRetire HumaDutWbBase.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutLoadCore HumaDutReadZero HumaDutEdge
 HumaDutEdgeRetire HumaDutReadLanes HumaDutRobDoneBase HumaDutTrapAgreement.
Import Bus LoadLogic ReadZero Pack Select.
From Huma Require Import HumaDutStateNextPlan HumaDutStateNextBase HumaDutStateNextStep
 HumaDutCapture HumaDutCapture1 HumaDutDest HumaDutDestTrace HumaDutPrfBank HumaDutPrfPort
 HumaDutPrf HumaDutPrfEdge HumaDutPrfUpdate HumaDutPrfHistory LatestVisibleWrite.
From Huma Require Import HumaDutStateNextCondition HumaDutStateNextHistory.
From Huma Require Import HumaDutStateNextTag HumaDutStateNextBundlePins HumaDutStateNextBundle HumaDutPc
 HumaDutStateNextRefine HumaDutStateNextOverwrite HumaDutStateNextCollision
 HumaDutArb HumaDutArbWriter HumaDutArbHistory HumaDutArbResults HumaDutArbReplay HumaDutPrfWriter.
From Huma Require Import HumaDutStateNextTimeline HumaDutStateNextVisible
 HumaDutWbRobSource HumaDutWbRobLatest HumaDutWbRobOwner HumaDutWbRobOrigin HumaDutWbRobRetained
 HumaDutRobDonePhysical HumaDutRobDoneCursor HumaDutRobDonePort HumaDutMatchDispatch.
From Huma Require Import HumaDutStateNextOwner HumaDutStateNextProducer HumaDutWbRobEdge
  HumaDutWbRobAlloc HumaDutWbRobTagTrace HumaDutRobFlags HumaDutRobDoneIndex HumaDutPriority.
From Huma Require Import HumaDutStateNextLocal HumaDutStateNextAge HumaDutStateNextInvariant
 HumaDutMatchDecodeBus HumaDutMatchLatch HumaDutMatchRename HumaDutMatchPipe
 HumaDutMatchExtract HumaDutMatchTree HumaDutMatchFtqLogic HumaDutStqWrite
 HumaDutWbRobEnqueue HumaDutWbRobOwned HumaDutWbRobDispatch HumaDutWbRobGeneration
 HumaDutWbRobHistory HumaDutWbRobOrdinary HumaDutRobDoneEnqueue HumaDutRobDoneRetention
 HumaDutRobDoneAllocation HumaDutRobDoneSurvivor HumaDutRobDoneHistory.
From Huma Require Import HumaDutWbRobMask HumaDutGprOrigin HumaDutGprOriginCert
 HumaDutGprOriginMatch HumaDutMatchDecode HumaDutTrapLogic HumaDutReadRoute.
From Huma Require Import HumaDutGprOriginCommit HumaDutSqNextReplay HumaDutSqNextDispatch
 HumaDutSqNextUpdate HumaDutSqNextAlloc HumaDutMatchPipeEdge HumaDutMatchRoutes HumaDutMatchPath
 HumaDutMatchMux HumaDutMatchReplay HumaDutWbRobRest HumaDutWbRobCapture HumaDutStq
 HumaDutStqProtocol HumaDutLoadHistory.
From Huma Require Import HumaDutStqFastTypeTree HumaDutStqFastTypeGate HumaDutStqFastTypeEval
 HumaDutStqFastTypePins HumaDutStqFastTypeFlow HumaDutStqFastTypeFault HumaDutStqFastTypeLink.
From Huma Require Import HumaDutStqFastTypeQNoAVector HumaDutNpc.
From Huma Require Import HumaDutStqFastTypeAlu HumaDutStqFastTypeAluVector HumaDutStqFastTypeQIssue
 HumaDutStqFastTypeQPlain HumaDutStqFastTypeQOrigin HumaDutStqFastTypeAmoCause HumaDutRobDoneEnqueue HumaDutStqFastTypeQRank.
From Huma Require Import HumaDutPipelineDut.
Import PipelineDut.
Module StqFastTypeQNoA.
Import StqFastTypeGate StqFastTypeEval StqFastTypeQNoAVector.
Definition classes c v (ok:bool) := other c -> allowed v=true /\ (ok=false -> v=0).
Section Decode.
Import StqFastTypeTree.
Lemma other_raw d st x : observed d st -> StqFastTypeTree.checked (row_at cells) x -> StqFastTypeQNoAVector.checked (bits x)=true ->
 let q:=queue x in classes (code st q) (StqWrite.cut (word st (id (raw x))) 0 5) (accepts st q).
Proof.
 intros H (Q & T & A & D & E3 & E35 & E99) C q.
 destruct (StqFastTypeQNoAVector.vector _ _ H _ Q _ T C) as (z & P & F).
 pose proof (MatchFtqBus.same _ _ _ _ _ P) as E.
 assert (U:atwidth (root (bits x)) 22).
 { destruct (bits x);cbn [tree root] in T |- *;
   [|destruct T as (_ & _ & _ & T)|destruct T as [_ [_ T]]];exact (width_of _ _ _ T). }
 destruct (good_tap d st H 5 (t (root (bits x)) 22 17) ltac:(lia)
   ltac:(split;[exact U|cbn [t offset size];lia])) as [L G].
 pose proof (upper_ok z (proj1 P)) as B.
 assert (J:pick st 5 (t (root (bits x)) 22 17)=upper z).
 { change (bitSlice (word st (id (root (bits x)))) 17 22=upper z).
   rewrite E,bitSlice_alt by lia. unfold bitSlice',upper. rewrite Z.shiftr_div_pow2 by lia.
   unfold upper in B. rewrite Z.shiftr_div_pow2 in B by lia. exact (Z.mod_small _ _ B). }
 rewrite J in G.
 assert (V:PhysicalGuard.read d st (id (valid x)) (accepts st q)).
 { destruct (good_tap d st H 1 (t q 43 10) ltac:(lia)
      ltac:(split;[exact Q|cbn [t offset size];lia])) as [K R].
   apply (compute _ _ H _ _ _ _ _ _ A). fold q.
   unfold ev,RV.resize,RV.cast,accepts in *. cbn [evalExpr sfbits]. rewrite R.
   destruct (bool1 _ K) as [b Z]. rewrite Z. destruct b;reflexivity. }
 assert (M:good d st 5 (op (raw x)) (if accepts st q then upper z else 0)).
 { split;[destruct (accepts _ _);lia|].
   apply (compute _ _ H _ _ _ _ _ _ D).
   apply Pack.resize_same;[lia|destruct (accepts _ _);lia|].
   unfold ev,band,repeat5,op,join,node,RV.cast. cbn [evalExpr sfbits].
   unfold ev in G. unfold PhysicalGuard.read in V. rewrite G,V.
   destruct (accepts st q).
   - change (value 5 (Z.land (upper z mod 2^5 mod 2^5) (Z.ones 5))=value 5 (upper z)).
     now rewrite Z.land_ones,!Z.mod_mod,(Z.mod_small _ _ B) by lia.
   - change (value 5 (Z.land (upper z mod 2^5 mod 2^5) 0)=value 5 0). now rewrite Z.land_0_r. }
 rewrite StqWrite.cut_zero by lia.
 rewrite (MatchFtqBus.same _ _ _ _ _ M),(Z.mod_small _ _ (proj1 M)).
 destruct (accepts st q).
 - intro W. split;[exact (F W)|discriminate].
 - intro W. split;[reflexivity|auto].
Qed.
End Decode.
Import StqFastTypeFlow MatchPipe MatchDecodeBus MatchExtract GprOrigin.
Module Fault := StqFastTypeFault.
Definition safe x v f := classes (x mod 128) v (f=?0).
Definition blocked z := cut z 8 1.
Definition obey z := safe (GprOriginMatch.insn z) (StqFastTypeLink.kind z) (blocked z).
Lemma ids i : (i<8)%nat ->
 id (StqFastTypeTree.queue (StqFastTypePins.port i))=queue_key i /\
 id (StqFastTypeTree.raw (StqFastTypePins.port i))=raw i.
Proof. do 8 (destruct i;[split;reflexivity|]);lia. Qed.
Lemma raw_ok d st i : observed d st -> (i<8)%nat ->
 safe (fst (fst (queued st i))) (slice st (single (raw i)) 5) (slice st (Loc (queue_key i) 10) 1).
Proof.
 intros H I. destruct (ids _ I) as [Q P].
 pose proof (other_raw _ _ _ H (StqFastTypePins.each i I) (StqFastTypeQNoAVector.pins i I)) as Y.
 unfold code,accepts,pick,t in Y. cbn [offset Bus.key] in Y. rewrite Q,P in Y.
 unfold safe. change (classes (cut (word st (queue_key i)) 11 32 mod 2^7)
    (cut (word st (raw i)) 0 5) (cut (word st (queue_key i)) 10 1=?0)).
 rewrite <- (StqWrite.cut_zero _ 7 ltac:(lia)).
 change (classes (cut (bitSlice (word st (queue_key i)) 11 (11+32)) 0 7)
    (cut (word st (raw i)) 0 5) (cut (word st (queue_key i)) 10 1=?0)).
 rewrite (nested _ 11 32 0 7 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)). exact Y.
Qed.
Lemma zero : safe 0 0 0.
Proof. intros _. split;reflexivity. Qed.
Lemma decoded_ok start env s j i : DutTrace.legal start env s (S j) -> (i<8)%nat ->
 safe (fst (fst (decoded (fst (s (S j))) i))) (db (fst (s (S j))) i) (Fault.db (fst (s (S j))) i).
Proof.
 intros L I. cbv zeta. pipeline_stage j L k Prev take_decode.

   rewrite (latchD _ _ _ _ _ L I),(Fault.latchD _ _ _ _ _ L I);
   match goal with |- safe _ ?v ?f => match type of L with DutTrace.legal _ _ _ ?n => change (safe (fst (fst (decoded (MatchReplay.at_cycle s n) i))) v f) end end;
   rewrite (MatchPipeEdge.decode _ _ _ _ _ L I);unfold MatchReplay.at_cycle.
 pipeline_cases Prev j Hold zero.
 - pose proof (DutEdge.previous _ _ _ _ L) as P.
   destruct (Frame.at_edge _ _ _ _ P) as [d H]. exact (raw_ok _ _ _ H I).
 - exact (Hold eq_refl).
Qed.
Lemma sent start env s j i : DutTrace.legal start env s j -> (i<8)%nat ->
 obey (word (fst (s j)) (in_key i)).
Proof.
 intros L I. change (safe (fst (fst (MatchLatch.packet (word (fst (s j)) (in_key i))))) (wb (fst (s j)) i) (Fault.wb (fst (s j)) i)). pipeline_stage j L k Prev take_rename.
   rewrite (input_rename _ _ _ _ _ L I),(dispatch _ _ _ _ _ L I),(Fault.dispatch _ _ _ _ _ L I).
 pipeline_cases Prev j Hold zero.
 - exact (decoded_ok _ _ _ _ _ L I).
 - specialize (Hold eq_refl).
   rewrite (latchR _ _ _ _ _ L I),(Fault.latchR _ _ _ _ _ L I).
   match goal with |- safe _ ?v ?f => change (safe (fst (fst (renamed (MatchReplay.at_cycle s (S j)) i))) v f) end.
   rewrite (MatchPipeEdge.rename _ _ _ _ _ L I). exact Hold.
Qed.
Theorem atom start env s t i :
 DutTrace.legal start env s (S t) -> (i<8)%nat ->
 StqFastTypeQOrigin.kind (fst (s (S t))) i=18 -> StqFastTypeAmoCause.opcode s t i=47.
Proof.
 intros L I A. rewrite (StqFastTypeQIssue.rename _ _ _ _ _ L I) in A.
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 unfold StqFastTypeAmoCause.opcode. set (w:=word (fst (s t)) (in_key i)) in *.
 destruct (Z.eq_dec (GprOriginMatch.insn w mod 128) 51) as [E|E].
 - pose proof (proj1 (StqFastTypeAlu.sent _ _ _ _ _ P I (or_introl E))) as B.
   fold w in B. rewrite A in B. discriminate.
 - destruct (Z.eq_dec (GprOriginMatch.insn w mod 128) 47) as [Y|Y];[exact Y|].
   pose proof (proj1 (sent _ _ _ _ _ P I (conj E Y))) as B.
   fold w in B. rewrite A in B. discriminate.
Qed.
(* Only opcode 0x2f on accepted store-queue requests is excluded. *)
Definition rv32im (s:nat->IFF) j :=
 forall t i,(S t<j)%nat -> let st:=fst (s (S t)) in
 RobEnqueue.active st i -> StqFastTypeQRank.req st i=true -> StqFastTypeAmoCause.opcode s t i<>47.
Theorem plain start env s j :
 DutTrace.legal start env s j -> rv32im s j -> StqFastTypeQPlain.no_atomic s j.
Proof.
 intros L R [|t] i B st A W T;[lia|].
 exact (R t i (proj2 B) A W (atom _ _ _ t i (WbRobRetained.prefix _ _ _ _ (S t) L ltac:(lia)) (proj1 A) T)).
Qed.
End StqFastTypeQNoA.
