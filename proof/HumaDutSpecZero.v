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
From Huma Require Import HumaDutGprPermitTree.
From Huma Require Import HumaDutMatchPipeEdge HumaDutMatchReplay HumaDutGprPermitEval
 HumaDutMatchPath HumaDutMatchMux HumaDutGprCommit HumaDutWb.
From Huma Require Import HumaDutGprPermitFlow HumaDutGprPermitPins HumaDutGprPermit
 HumaDutMatchRoutes HumaDutGprOriginLink HumaDutReclaim HumaDutArbKill HumaDutCsrIrq.
Import GprPermitTree GprPermitFast GprPermitEval.
From Huma Require Import HumaDutGprPositiveMask.
From Huma Require Import HumaDutGprPositivePins.
From Huma Require Import HumaDutGprPositiveBit.
From Huma Require Import HumaDutGprPositiveOp.
From Huma Require Import HumaDutGprPositiveFields.
From Huma Require Import HumaDutGprPositiveFlow HumaDutStqFastTypeFault.
From Huma Require Import HumaDutGprPositiveReplay HumaDutSpecMap.
Module SpecZero.
Import GprPositiveFlow GprPositiveOp MatchPipe MatchDecodeBus MatchExtract GprPositiveFields GprPositivePins.
Module En:=GprPermitFlow.
Lemma one d st k b:PhysicalGuard.read d st k b -> word st k mod 2^1=Z.b2z b.
Proof. intro R. unfold word. rewrite (proj2 (PhysicalGuard.field _ _ _ _ R)). destruct b;reflexivity. Qed.
Definition safe a f b := b=1 -> f=0 -> a<>0.
Lemma raw_ok d st i:observed d st -> (i<8)%nat ->
 safe (slice st (single (raw Rd i)) 6) (slice st (single (raw Fp i)) 1)
      (slice st (single (En.raw i)) 1).
Proof.
 intros H I. destruct (GprPermit.ids _ I) as [_ P].
 destruct (GprPositivePins.wires _ I) as [_ A].
 pose proof (GprPositivePins.mux _ I) as D.
 pose proof (GprPermitPins.each _ I) as (Q & V & _ & T & K & J).
 set (x:=GprPermitPins.port i) in *. set (r:=GprPositivePins.port i) in *.
 unfold field in A. cbv zeta in A. rewrite !andb_true_iff in A.
 destruct A as [[[[[[[[[[[[_ _] _] _] _] _] _] _] AD] NZ] U] SP] FP].
 pose proof (PhysicalPc.get d st H _ _ _ _ (width_of _ _ _ D)) as Index.
 pose proof (GprPositiveBit.tap d st H _ _ 16 _ (GprPositiveBit.width _ _ T)
   ltac:(lia) ltac:(lia) eq_refl) as B.
 pose proof (tap_bit d st H _ _ _ V) as Val.
 pose proof (tap_bit d st H _ _ _ (width_of _ _ _ (GprPositiveMask.extract _ _ _ _ U))) as Nonzero.
 pose proof (TrapLogic.band _ _ H _ _ _ _ _ _ _ K B Nonzero) as Mid.
 pose proof (TrapLogic.band _ _ H _ _ _ _ _ _ _ J Mid Val) as Last.
 pose proof (GprPositiveBit.tap d st H _ _ 6 _ (fp_w _ FP) ltac:(lia) ltac:(lia) eq_refl) as Bit.
 pose proof (TrapLogic.band _ _ H _ _ _ _ _ _ _ (GprPositiveMask.extract _ _ _ _ SP) Bit Val) as Supp.
 unfold safe. change (cut (word st (En.raw i)) 0 1=1 ->
   cut (word st (id (suppress r))) 0 1=0 -> cut (word st (id (addr r))) 0 6<>0).
 rewrite <-P. unfold cut. rewrite !StqWrite.cut_zero by lia.
 rewrite (one _ _ _ _ Last),(one _ _ _ _ Supp).
 assert (L:forall b,Z.b2z b=1 -> b=true) by (intros [];[reflexivity|discriminate]).
 intros E F Z. apply L in E. apply andb_true_iff in E as [E On].
 apply andb_true_iff in E as [_ N].
 rewrite On,andb_true_r in F. assert (L0:forall b,Z.b2z b=0 -> b=false) by (intros [];[discriminate|reflexivity]). apply L0 in F.
 rewrite F in Bit. rewrite On in Val.
 rewrite (enabled _ _ H _ _ _ _ AD Index Val),(Z.mod_small _ _ (proj1 Index)) in Z.
 pose proof (nz_pin _ _ H _ _ _ NZ Index) as NZ0. rewrite Z in NZ0.
 pose proof (union _ _ H _ _ _ false U NZ0 Bit) as OFF.
 rewrite (ReadRoute.bit_value _ _ _ _ OFF) in N. discriminate.
Qed.
Lemma decoded start env s j i:DutTrace.legal start env s (S j) -> (i<8)%nat ->
 let st:=fst (s (S j)) in safe (db Rd st i) (db Fp st i) (En.db st i).
Proof.
 induction j as [|j IH];intros L I;cbv zeta;
   rewrite (latchD _ _ _ _ _ Rd L I),(latchD _ _ _ _ _ Fp L I),(En.latchD _ _ _ _ _ L I).
 - rewrite (GprPermit.reset0 _ _ _ _ L). intro E. discriminate E.
 - destruct (powered _);[|intro E;discriminate E]. pose proof (DutEdge.previous _ _ _ _ L) as P.
   destruct (take_decode _);[|exact (IH P I)].
   destruct (Frame.at_edge _ _ _ _ P) as [d H]. exact (raw_ok _ _ _ H I).
Qed.
Record pins:=Pins{mid:link;invfp:link;gate:link;permit:link;fpbit:link}.
Definition ports:=[Pins (L 168045 527%nat 180%nat) (L 169262 2%nat 328%nat) (L 176958 525%nat 272%nat) (L 256305 863%nat 223%nat) (L 256306 863%nat 224%nat);
Pins (L 168268 527%nat 183%nat) (L 169277 2%nat 540%nat) (L 177001 525%nat 274%nat) (L 256334 863%nat 252%nat) (L 256335 863%nat 253%nat);
Pins (L 168373 527%nat 186%nat) (L 169291 2%nat 758%nat) (L 177042 525%nat 276%nat) (L 256363 863%nat 281%nat) (L 256364 863%nat 282%nat);
Pins (L 168535 527%nat 189%nat) (L 169307 2%nat 982%nat) (L 177077 525%nat 278%nat) (L 256392 863%nat 310%nat) (L 256393 863%nat 311%nat);
Pins (L 168739 527%nat 192%nat) (L 169322 2%nat 1212%nat) (L 177106 525%nat 280%nat) (L 256421 863%nat 339%nat) (L 256422 863%nat 340%nat);
Pins (L 168900 527%nat 195%nat) (L 169337 3%nat 48%nat) (L 177141 525%nat 282%nat) (L 256450 863%nat 368%nat) (L 256451 863%nat 369%nat);
Pins (L 169056 527%nat 198%nat) (L 169355 3%nat 290%nat) (L 177155 525%nat 284%nat) (L 256479 863%nat 397%nat) (L 256480 863%nat 398%nat);
Pins (L 169216 527%nat 202%nat) (L 169220 3%nat 538%nat) (L 177164 525%nat 286%nat) (L 256508 863%nat 426%nat) (L 256509 863%nat 427%nat)].
Definition port i:=nth i ports (hd (Pins (L 0 0 0) (L 0 0 0) (L 0 0 0) (L 0 0 0) (L 0 0 0)) ports).
Definition wires i :=
 let p:=port i in
 drives (SpecMap.enable i) 1 (band (op (mid p)) (op (invfp p))) /\
 drives (mid p) 1 (band (op (gate p)) (op (permit p))) /\
 drives (invfp p) 1 (uexpr true (neg (op (fpbit p)))) /\
 atwidth (gate p) 1 /\ atwidth (permit p) 1 /\ atwidth (fpbit p) 1 /\
 id (permit p)=En.dec i /\ id (fpbit p)=dec Fp i /\ id (SpecMap.dest i)=dec Rd i.
Lemma checked i:(i<8)%nat -> wires i.
Proof. intro I. do 8 (destruct i;[vm_compute;repeat split;discriminate|]);lia. Qed.
Lemma invert_fp d st p:observed d st ->
 drives (invfp p) 1 (uexpr true (neg (op (fpbit p)))) ->
 atwidth (fpbit p) 1 ->
 PhysicalGuard.read d st (id (invfp p)) (negb (flag st (id (fpbit p)))).
Proof.
 intros H D T. apply (compute _ _ H _ _ _ _ _ _ D).
 pose proof (tap_bit _ _ H _ _ _ T) as V.
 unfold ev,uexpr,neg,RV.resize,RV.cast,op,node. cbn [evalExpr sfbits].
 unfold PhysicalGuard.read in V. rewrite V. destruct (flag st _);reflexivity.
Qed.
Theorem no_hit start env s j i:DutTrace.legal start env s (S j) -> (i<8)%nat ->
 SpecMap.hit (fst (s (S j))) 0 i=false.
Proof.
 intros L I. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 set (st:=fst (s (S j))) in *.
 destruct (checked i I) as (D&M&F&A&B&C&P&X&Y).
 pose proof (tap_bit d st H _ _ _ B) as E.
 pose proof (tap_bit d st H _ _ _ C) as Z.
 pose proof (TrapLogic.band _ _ H _ _ _ _ _ _ _ M (tap_bit _ _ H _ _ _ A) E) as U.
 pose proof (TrapLogic.band _ _ H _ _ _ _ _ _ _ D U (invert_fp _ _ _ H F C)) as R.
 unfold SpecMap.hit. rewrite (ReadRoute.bit_value _ _ _ _ R).
 pose proof (decoded _ _ _ _ _ L I) as K.
 change (safe (cut (word st (dec Rd i)) 0 6) (cut (word st (dec Fp i)) 0 1) (cut (word st (En.dec i)) 0 1)) in K.
 unfold cut in K. rewrite <-P,<-X,<-Y,!StqWrite.cut_zero,(one _ _ _ _ E),(one _ _ _ _ Z) in K by lia.
 destruct (flag st (id (permit (port i)))),(flag st (id (fpbit (port i))));try now rewrite ?andb_false_r.
 destruct (word st (id (SpecMap.dest i)) =? 0) eqn:J;[|apply andb_false_r].
 exfalso. apply (K eq_refl eq_refl). apply Z.eqb_eq in J. rewrite J. reflexivity.
Qed.
End SpecZero.
