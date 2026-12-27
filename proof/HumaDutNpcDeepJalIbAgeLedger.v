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

From Huma Require Import HumaDutReadZero HumaDutPc HumaDutFetchLine.
Import Bus Pack Select ReadZero.
From Huma Require Import HumaDutDest HumaDutFtqPcIndex HumaDutReadBank HumaDutCapture HumaDutCapture0 HumaDutEdge HumaDutEdgeRetire.
Import FtqPcIndex.
From Huma Require Import HumaDutMatchFtq HumaDutMatchFtqLogic.
From Huma Require Import HumaDutWalkNextIqArray.
Import MatchFtqBus WalkIq.
From Huma Require Import HumaDutWalkNextIqMask HumaDutStqPack.
From Huma Require Import HumaDutWalkNextIqRead HumaDutArbBus HumaDutLoadCore HumaDutStqWrite HumaDutWalkNextIqFlat.
Import ArbBus LoadLogic.
From Huma Require Import HumaDutNpcDeepJalIqFields HumaDutNpcDeepFormats HumaDutNpcNextDirect HumaDutStatusBits HumaDutNpcNextField
 HumaDutArb HumaDutArbGate HumaDutNpcDeepIqBranch HumaDutNpc HumaDutCsrIrq HumaDutExMulMask.
Import ReadZero NpcDeepJalIqFields.
From Huma Require Import HumaDutNpcDeepJalIqPins HumaDutWbRobMask.
Import NpcDeepJalIqPins.
From Huma Require Import HumaDutNpcDeepJalIqCircuit.
Import NpcDeepJalIqCircuit.
From Huma Require Import HumaDutNpcDeepJalIqOffset HumaDutNpcDeepJalIqOrigin
 HumaDutNpcDeepJalIqTrace HumaDutNpcDeepJalIqGroup HumaDutMatchFront HumaDutWalkNextIqOrigin HumaDutWbRobRetained
 HumaDutNpcDeepJalPdControl HumaDutNpcDeepJalPdKind HumaDutNpcDeepJalPdVote HumaDutNpcDeepJalPdTarget HumaDutNpcDeepJalPdFirst
 HumaDutNpcDeepJalFifoBase HumaDutNpcDeepJalPath HumaDutNpcDeepJalFront HumaDutNpcDeepPickAssignment HumaDutRobDoneExecute
 HumaDutRobDoneEnqueue HumaDutGprOriginMatch HumaDutMatchExtract HumaDutMatchSource HumaDutStq HumaDutMatchDecodeBus.
Import MatchFront NpcDeepJalIqOrigin.
From Huma Require Import HumaDutNpcDeepJalIqClass HumaDutNpcDeepJalPdVector HumaDutReadRoute
 HumaDutNpcNextCond HumaDutRobDoneGrant HumaDutReclaim.
From Huma Require Import HumaDutNpcDeepJalFifoMux HumaDutNpcDeepJalFifoTrace HumaDutNpcDeepJalFifoBits HumaDutNpcDeepJalFifoEdge
 HumaDutPclenFifoRead HumaDutMatchHold HumaDutPclenFifoBus HumaDutPclenFifoData HumaDutFrontValidPins.
From Huma Require Import HumaDutNpcDeepJalIqStop HumaDutNpcDeepJalIqKeep.
Import NpcDeepJalIqStop NpcDeepJalIqKeep.
From Huma Require Import HumaDutNpcDeepJalIqHeld HumaDutNpcDeepJalIqInstr HumaDutMatchFtqEdge HumaDutMatchFtqMask.
From Huma Require Import HumaDutNpcDeepJalIbFire HumaDutMatchPipe HumaDutMatchLatch HumaDutMatchPipeEdge.
Import ExMulMask.
From Huma Require Import HumaDutNpcDeepJalIbEntry HumaDutRobFlags HumaDutWbRobReflect.
Import NpcDeepJalIbFire NpcDeepJalIbEntry WbRobReflect.
From Huma Require Import HumaDutNpcDeepJalIbMux.
Import NpcDeepJalIbMux.
From Huma Require Import HumaDutNpcDeepJalIbTable HumaDutNpcDeepJalIbSelected HumaDutNpcDeepJalIbArray HumaDutNpcDeepJalIbRead.
Import NpcDeepJalIbTable NpcDeepJalIbSelected.
From Huma Require Import HumaDutNpcDeepJalIbLayout HumaDutNpcDeepJalIbBank.
Import NpcDeepJalIbLayout NpcDeepJalIbBank.
From Huma Require Import HumaDutNpcDeepJalIbEdge.
Import NpcDeepJalIbEdge MatchDecodeBus.
From Huma Require Import HumaDutNpcDeepJalIbQueue HumaDutFrontPacket HumaDutMatchFtqOrigin HumaDutMatchReplay.
Import NpcDeepJalIbQueue MatchPipeEdge NpcDeepJalPath.
From Huma Require Import HumaDutRobDoneTally.
From Huma Require Import HumaDutNpcDeepJalIbRank HumaDutSqCursor.
Import NpcDeepJalIbRank.
From Huma Require Import HumaDutNpcDeepJalIbCompare HumaDutNpcDeepJalIbOrigin.
Import NpcDeepJalIbCompare NpcDeepJalIbOrigin.
From Huma Require Import HumaDutNpcDeepJalIbUnique HumaDutStqFastTypeQBOrigin HumaDutStqFastTypeQBPack HumaDutStqFastTypeQBPrefix HumaDutStqFastTypeQBFire HumaDutGprPositivePins.
From Huma Require Import HumaDutNpcDeepJalIbAgeMatch.
Import NpcDeepJalIbAgeMatch.
From Huma Require Import HumaDutNpcDeepJalIbAgeReduce.
Import NpcDeepJalIbAgeReduce.
From Huma Require Import HumaDutNpcDeepJalIbAgePush.
Import NpcDeepJalIbAgePush.
From Huma Require Import HumaDutNpcDeepJalIbAgeDepth.
Import NpcDeepJalIbAgeDepth.
From Huma Require Import HumaDutNpcDeepJalIbAgePop.
Import NpcDeepJalIbAgePop.
From Huma Require Import HumaDutNpcDeepJalIbAgeNext.
Import NpcDeepJalIbAgeNext.
From Huma Require Import HumaDutNpcDeepJalIbAgeLive.
Import NpcDeepJalIbAgeLive.
From Huma Require Import HumaDutNpcDeepJalIbAgeOrigin HumaDutFrontTail HumaDutNpcDeepBackLeast.
From Huma Require Import HumaDutNpcDeepJalIbAgeCapacity.
Import NpcDeepJalIbAgeCapacity.
From Huma Require Import HumaDutNpcDeepJalIbAgeTail.
Import NpcDeepJalIbAgeTail.
From Huma Require Import HumaDutNpcDeepJalIbAgeDistance HumaDutStqFastTypeQBNoKill HumaDutStqFastTypeQBSpan.
Import NpcDeepJalIbAgeDistance.
From Huma Require Import HumaDutNpcDeepJalIbAgeLaunch.
Import NpcDeepJalIbAgeLaunch.
From Huma Require Import HumaDutNpcDeepJalIbAgeCover HumaDutNpcDeepLifeRow HumaDutNpcDeepBackRead.

From Huma Require Import HumaDutNpcDeepJalIbAgeCommit HumaDutNpcDeepJalIbAgeSpace.
Import NpcDeepJalIbAgeCommit NpcDeepJalIbAgeSpace.

From Huma Require Import HumaDutNpcDeepJalIbAgeCounter HumaDutNpcDeepJalIbAgeGate.
Module NpcDeepJalIbAgeLedger.
Definition debit st:=if flag st 236994 then 0 else pop st.
Definition lost st:=if flag st 236994 then discard st else 0.
Fixpoint total (f:State->Z) s j:=match j with O=>0|S v=>total f s v+f (cycle s v) end.
Definition older s h j:=ftqcount (cycle s h)-(total debit s j-total debit s h).
Definition groups s h j:=age s h j-(total lost s j-total lost s h).
Lemma debit_range st:0<=debit st<=8.
Proof. pose proof (RobTally.range (accepted st) 8). unfold debit,pop. destruct (flag _ _);lia. Qed.
Lemma older_tick s h j:older s h (S j)=older s h j-debit (cycle s j).
Proof. unfold older;cbn [total];lia. Qed.
Lemma groups_tick s h j:groups s h (S j)=groups s h j+alloc (cycle s j)-lost (cycle s j).
Proof. unfold groups;rewrite clock;cbn [total];lia. Qed.
Lemma older_le s h a b:(a<=b)%nat -> older s h b<=older s h a.
Proof. induction 1;[lia|]. rewrite older_tick. pose proof (debit_range (cycle s m));lia. Qed.
Definition valid s h j:=let st:=cycle s j in
 0<=older s h j /\ 0<groups s h j /\ ftqcount st=older s h j+groups s h j /\
 ftqcount st<=64 /\ ftq st=(ftq (cycle s h)+groups s h j) mod 64 /\ intact s h j.
Lemma born init env s h:DutTrace.legal init env s (S h) -> powered (env h)=true ->
 flag (cycle s h) 89879=false -> alloc (cycle s h)=1 -> 0<=older s h (S h) ->
 valid s h (S h).
Proof.
 intros L W F A O.
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
 destruct (NpcDeepJalIbAgeGate.granted d (cycle s h) H A) as [B N].
 pose proof (NpcDeepJalIbAgeCounter.update _ _ _ _ L) as C.
 pose proof (FrontTail.update _ _ _ _ L) as P.
 rewrite W in C,P. unfold NpcDeepJalIbAgeCounter.next in C. unfold FrontTail.next in P.
 change (ftqcount (cycle s (S h))=if flag (cycle s h) 89879 then 0 else if flag (cycle s h) 236994 then recover (cycle s h) else after (cycle s h)) in C.
 rewrite F,N in C. unfold cycle, MatchReplay.at_cycle in F,N. rewrite F,N in P.
 assert (G:groups s h (S h)=1).
 { rewrite groups_tick,A. unfold groups,age,lost,cycle,MatchReplay.at_cycle. rewrite N;lia. }
 assert (D:older s h (S h)=ftqcount (cycle s h)-pop (cycle s h)).
 { rewrite older_tick. unfold older,debit,cycle,MatchReplay.at_cycle. rewrite N;lia. }
 pose proof (RobTally.range (accepted (cycle s h)) 8) as R. fold (pop (cycle s h)) in R.
 unfold valid. cbv zeta. rewrite C,G. unfold after. rewrite A,Z.mod_small by lia.
 split;[assumption|]. split;[lia|]. split;[lia|]. split;[lia|]. split;[rewrite <-A;exact P|intros v V;lia].
Qed.

Lemma back st x g:ftq st=(x+g) mod 64 ->
 (word st 236993+1) mod 64=(x+(g-discard st)) mod 64.
Proof.
 intro H. unfold discard. rewrite Z.add_sub_assoc,Zminus_mod_idemp_r,<-Zminus_mod_idemp_l,<-H by lia.
 replace (ftq st-(ftq st-(word st 236993+1) mod 64)) with ((word st 236993+1) mod 64) by lia.
 now rewrite Z.mod_mod by lia.
Qed.
Lemma safe_write d s h j:observed d (cycle s j) -> valid s h j -> intact s h (S j).
Proof.
 intros H (O&G&X&B&T&I) v V.
 destruct (Nat.eq_dec v j) as [->|N];[|apply I;lia].
 apply (separated _ _ _ T G). pose proof (range (cycle s j)) as A.
 destruct (Z.eq_dec (alloc (cycle s j)) 1) as [F|F];[pose proof (NpcDeepJalIbAgeGate.granted d _ H F)|];lia.
Qed.
Lemma advance init env s h j:DutTrace.legal init env s (S j) -> powered (env j)=true ->
 flag (cycle s j) 89879=false -> valid s h j -> 0<=older s h (S j) ->
 (flag (cycle s j) 236994=true -> 0<groups s h (S j)) -> valid s h (S j).
Proof.
 intros L W F V O Y.
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
 pose proof (safe_write _ _ _ _ H V) as U.
 destruct V as (R&G&X&B&T&I).
 pose proof (NpcDeepJalIbAgeCounter.update _ _ _ _ L) as C.
 pose proof (FrontTail.update _ _ _ _ L) as P.
 rewrite W in C,P. unfold NpcDeepJalIbAgeCounter.next in C. unfold FrontTail.next in P.
 change (ftqcount (cycle s (S j))=if flag (cycle s j) 89879 then 0 else if flag (cycle s j) 236994 then recover (cycle s j) else after (cycle s j)) in C.
 change (ftq (cycle s (S j))=if flag (cycle s j) 89879 then 0 else if flag (cycle s j) 236994 then (word (cycle s j) 236993+1) mod 64 else (ftq (cycle s j)+alloc (cycle s j)) mod 64) in P.
 pose proof (range (cycle s j)) as A.
 pose proof (NpcDeepJalIbAgeGate.granted d (cycle s j) H) as M.
 assert (D:ftqcount (cycle s j)+alloc (cycle s j)<=64).
 { destruct (Z.eq_dec (alloc (cycle s j)) 1) as [Q|Q];[specialize (M Q)|];lia. }
 pose proof (debit_range (cycle s j)) as K.
 rewrite F in C,P. unfold valid. cbv zeta. rewrite C,P.
 rewrite groups_tick in Y |- *. rewrite older_tick in O |- *. unfold lost,debit in *.
 destruct (flag (cycle s j) 236994) eqn:N.
 - specialize (Y eq_refl).
   assert (Z:alloc (cycle s j)=0) by (destruct (Z.eq_dec (alloc (cycle s j)) 1) as [Q|Q];[specialize (M Q);intuition discriminate|lia]).
   pose proof (Z.mod_pos_bound (ftq (cycle s j)-(word (cycle s j) 236993+1) mod 64) 64 ltac:(lia)) as HH.
   fold (discard (cycle s j)) in HH.
   unfold recover. rewrite Z.mod_small by lia. rewrite Z,Z.add_0_r.
   split;[lia|]. split;[lia|]. split;[lia|]. split;[lia|]. split;[apply back;exact T|exact U].
 - unfold after. rewrite Z.mod_small by lia. rewrite Z.sub_0_r.
   split;[lia|]. split;[lia|]. split;[lia|]. split;[lia|]. split;[|exact U].
   rewrite T,Z.add_mod_idemp_l,Z.add_assoc by lia. reflexivity.
Qed.
End NpcDeepJalIbAgeLedger.
