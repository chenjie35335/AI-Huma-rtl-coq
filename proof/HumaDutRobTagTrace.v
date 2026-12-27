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
From Huma Require Import HumaDutEdge HumaDutReadZero HumaDutPrfBank HumaDutPrfPort HumaDutDest.
From Huma Require Import HumaDutPrf HumaDutReadBank HumaDutEdgeRetire HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutPrfEdge HumaDutPrfUpdate HumaDutPrfHistory HumaDutPrfWriter HumaDutReadRoute.
Import PrfEdge.
From Huma Require Import HumaDutArb.
Import Arb.
From Huma Require Import HumaDutArbSources HumaDutArbLatch HumaDutArbKill HumaDutArbVectors HumaDutArbBus.
Import ArbSources.
From Huma Require Import HumaDutArbIssue HumaDutArbProducer HumaDutArbExec HumaDutArbInteger.
From Huma Require Import HumaDutArbResults.
From Huma Require Import HumaDutWbRobRest HumaDutWbRobEdge HumaDutWbRobRetained HumaDutWbRobAlloc
 HumaDutMatchTree HumaDutMatchDispatch HumaDutMatchMux HumaDutMatchRoutes HumaDutMatchLatch
 HumaDutMatchPath HumaDutStqWrite HumaDutCapture.
From Huma Require Import HumaDutGprOriginCert HumaDutGprOriginEdge HumaDutWbRobOrigin.
From Huma Require Import HumaDutGprCommit HumaDutWb HumaDutRobMask HumaDutRobFlags
 HumaDutCsrIrq HumaDutRobDoneIndex HumaDutRobDoneBase HumaDutRobDoneCursor HumaDutRobDonePort
 HumaDutRobDonePhysical HumaDutSqNextFields HumaDutSqNextEntries HumaDutGprOriginDispatch
 HumaDutWbRobCapture HumaDutMatchHistory HumaDutMatchReplay HumaDutMatchWrite.
From Huma Require Import HumaDutGprOrigin HumaDutMatchRead HumaDutMatchMux HumaDutMatchPort
  HumaDutFetchLine HumaDutCapture0 HumaDutPriority HumaDutChecker HumaDutLoadDecode.
From Huma Require Import HumaDutRobSlice HumaDutRobTagCert HumaDutGprOriginMatch HumaDutMatchRobPath
 HumaDutGprOriginLink HumaDutMatchFtqRead HumaDutMatchDecodeBus HumaDutMatchDispatch.
Module RobTagTrace.
Import RobTagCert.
Definition get a (v:Z*Z*Z) := match a with Group=>snd (fst v) | Lane=>snd v end.
Lemma sample init env s j n a: DutTrace.legal init env s (S j) -> (n<128)%nat ->
 let st:=fst (s j) in word (fst (s (S j))) (key n a) =
 if flag st PhysicalGuard.running then
 if WbRobEdge.replaced st n then
 StqWrite.cut (word st (id (WbRobRest.fresh (WbRobEdge.entry n)))) (off a) (width a)
 else word st (key n a) else 0.
Proof.
 intros L N st. pose proof (at_n O WbRobEdge.tails n _ a checked
  (nth_error_nth' WbRobEdge.tails WbRobEdge.dummy N)) as [D C].
 rewrite Nat.add_0_l in D,C.
 pose proof (RobSlice.capture _ _ _ _ n (pin n a) (off a) (width a) L N
    ltac:(destruct a;cbn;lia) ltac:(destruct a;cbn;lia) ltac:(destruct a;cbn;lia) D C) as E.
 rewrite pin_id in E. exact E.
Qed.
Local Opaque MatchHistory.rows WbRobEdge.tails.
Theorem history init env s j n r a:
 DutTrace.legal init env s (S j) -> nth_error MatchHistory.rows n=Some r ->
 word (fst (s (S j))) (key n a)=get a (MatchRobPath.read s (MatchRobPath.rob env s (S j) n r)).
Proof.
 intros L R. assert (N:(n<128)%nat).
 { rewrite <-MatchReplay.sized. apply nth_error_Some. rewrite R. discriminate. }
 induction j as [|j IH];rewrite (sample _ _ _ _ _ _ L N).
 - rewrite (GprOrigin.first _ _ _ (DutEdge.previous _ _ _ _ L)). destruct a;reflexivity.
 - pose proof (DutEdge.previous _ _ _ _ L) as P.
   cbn [MatchRobPath.rob] in IH |- *. unfold MatchReplay.at_cycle.
   rewrite (GprOriginMatch.same _ _ _ R).
   destruct (flag (fst (s (S j))) PhysicalGuard.running);[|destruct a;reflexivity].
   destruct (flag (fst (s (S j))) (id (MatchWrite.enable r)));[|exact (IH P)].
   pose proof (MatchPath.packet_at_write _ _ _ _ _ _ P R) as A.
   change (MatchDispatch.view (word (fst (s (S j))) (id (MatchWrite.data r))) =
     MatchReplay.input_packet s j n) in A.
   rewrite (MatchRobPath.packet _ _ _ _ _ (DutEdge.previous _ _ _ _ P)),
     (proj1 (MatchPath.lookup _ _ R)) in A.
   rewrite (proj1 (WbRobOrigin.bank n N)),<-A. destruct a;reflexivity.
Qed.
Theorem read init env s j i a :
 DutTrace.legal init env s (S j) -> (i<8)%nat ->
 Z.to_nat (MatchRead.robid (fst (s (S j))) i)=RobPhysical.index (fst (s (S j))) i ->
 StqWrite.cut (word (fst (s (S j))) (Dest.row i)) (off a) (width a)=
 get a (MatchRobPath.read s (MatchRobPath.retired env s (S j) i)).
Proof.
 intros L I NZ. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 pose proof (RobCursor.on_trace _ _ _ _ L) as V.
 rewrite (RobPhysical.read _ _ _ H V I). unfold MatchRobPath.retired,MatchReplay.at_cycle.
 set (st:=fst (s (S j))). set (n:=RobPhysical.index st i).
 assert (N:(n<128)%nat) by exact (proj1 (RobPort.coordinates _ _ V I)).
 change (Z.to_nat (MatchRead.robid st i)=n) in NZ. rewrite NZ. destruct (nth_error MatchHistory.rows n) as [r|] eqn:R.
 - rewrite <- (history _ _ _ _ _ _ a L R).
   assert (A:(n mod 8 < 8)%nat) by (apply Nat.mod_upper_bound;lia).
   assert (B:(n/8 < 16)%nat) by (apply Nat.div_lt_upper_bound;lia).
   exact (SqNextFields.read d st H (n mod 8) (n/8) (off a) (key n a) (width a) A B
     ltac:(destruct a;reflexivity)).
 - apply nth_error_None in R. rewrite MatchReplay.sized in R. lia.
Qed.
Theorem tags init env s j i a m :
 DutTrace.legal init env s (S j) -> (i<8)%nat ->
 Z.to_nat (MatchRead.robid (fst (s (S j))) i)=RobPhysical.index (fst (s (S j))) i ->
 MatchRobPath.retired env s (S j) i=Some (a,m) ->
 let z:=MatchDecodeBus.queued (fst (s a)) m in
 snd (fst z)=MatchFtqRead.ftq (fst (s (S j))) i /\ snd z=MatchFtqRead.lane (fst (s (S j))) i.
Proof.
 intros L I N R z. pose proof (read _ _ _ _ _ Group L I N) as Q.
 pose proof (read _ _ _ _ _ Lane L I N) as D. rewrite R in Q,D.
 exact (conj (eq_sym Q) (eq_sym D)).
Qed.
Theorem nonempty init env s j i : DutTrace.legal init env s (S j) -> (i<8)%nat ->
 GprOriginMatch.insn (GprOrigin.source s (S j) i)<>0 ->
 exists a m, MatchRobPath.retired env s (S j) i=Some (a,m) /\
 let z:=MatchDecodeBus.queued (fst (s a)) m in
 z<>MatchDecodeBus.cleared /\ snd (fst z)=MatchFtqRead.ftq (fst (s (S j))) i /\
 snd z=MatchFtqRead.lane (fst (s (S j))) i.
Proof.
 intros L I N. assert (P:GprOrigin.source s (S j) i<>0) by (intro X;rewrite X in N;apply N;reflexivity).
 rewrite <-(GprOriginLink.same_packet _ _ _ _ _ L I P),(MatchRobPath.exact_word _ _ _ _ _ L) in N.
 destruct (MatchRobPath.retired env s (S j) i) as [[a m]|] eqn:R;[|exfalso;apply N;reflexivity].
 exists a,m. split;[reflexivity|]. split.
 2: { refine (tags _ _ _ _ _ _ _ L I _ R).
      rewrite (GprOriginLink.row_id _ _ _ _ _ L I),
       (GprOriginLink.retained _ _ _ _ (RobPhysical.index (fst (s (S j))) i) L
       (proj1 (RobPort.coordinates _ _ (RobCursor.on_trace _ _ _ _ L) I)) P).
      exact (Nat2Z.id _). }
 intro X. apply N. change (fst (fst (MatchDecodeBus.queued (fst (s a)) m))=0).
 rewrite X. reflexivity.
Qed.
End RobTagTrace.
