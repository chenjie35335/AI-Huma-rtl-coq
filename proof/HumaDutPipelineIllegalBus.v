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
 HumaDutNpcNextProducer HumaDutWbRobRetained HumaDutStqWrite HumaDutArbBus HumaDutCapture HumaDutMatchExtract HumaDutMatchTree HumaDutArbCheck HumaDutGprLastImmPins HumaDutWbRobMask.
From Huma Require Import HumaDutNpcDeepLaunch HumaDutNpcNextBru HumaDutNpcNextCond.
From Huma Require Import HumaDutReadZero HumaDutExAluWinner HumaDutPrfEdge HumaDutPc.
From Huma Require Import HumaDutNpcNextDirect HumaDutNpcNextIndirect HumaDutNpcNextField HumaDutNpcNextImm
  HumaDutStatusBits HumaDutExMulProduct HumaDutLoadHistory HumaDutPclenDecode HumaDutPclenIdu HumaDutMatchDecodeBus.
From Huma Require Import HumaDutNpcDeepFormats HumaDutNpcDeepVector HumaDutArb HumaDutArbGate
  HumaDutStqFastTypeTree HumaDutStqFastTypePins HumaDutStqFastTypeGate HumaDutStqFastTypeEval
  HumaDutGprPositiveBit HumaDutMatchFtqLogic.
From Huma Require Import HumaDutNpcDeepDecode HumaDutNpcDeepPins HumaDutStqFastTypeAlu
 HumaDutSeqFetch HumaDutGprOpPins HumaDutGprPositiveOp HumaDutTrapLogic HumaDutGprPositivePins.
From Huma Require Import HumaDutCsrPathVector.
From Huma Require Import HumaDutReadTree HumaDutGprLastImmPins HumaDutCsrNormalImmediate HumaDutMatchExtract.
From Huma Require Import HumaDutCsrPathClass HumaDutCsrPathId.
From Huma Require Import HumaDutCsrPathClassRaw HumaDutGprPermitPins HumaDutGprPositivePins HumaDutGprPermitTree.
From Huma Require Import HumaDutCsrPathMark HumaDutPipelineSeipVector.
From Huma Require Import HumaDutGprLastImmRaw HumaDutMatchExtract.
From Huma Require Import HumaDutPipelineSeipKnownBus HumaDutReclaim.
Module PipelineIllegalBus.
Import ReadZero StqFastTypeTree MatchTree MatchExtract CsrPathMark PipelineSeipKnownBus.
Lemma absent d st i: observed d st -> (i<8)%nat ->
 let q:=queue (StqFastTypePins.port i) in
 ~In (pick st 12 (t q 43 31)) addresses ->
 PhysicalGuard.read d st (id (snd (mark i))) false.
Proof.
 intros H I q A. destruct (pins i I) as (R&W&V&C).
 destruct (StqFastTypePins.each _ I) as (Q&_).
 destruct (good_tap d st H 12 (t q 43 31) ltac:(lia) ltac:(split;[exact Q|cbn [t offset size];lia])) as [B F].
 destruct (evaluate _ _ _ H W) as [X E].
 assert (J:contents st (terms i)=0).
 { apply Z.bits_inj'. intros b L. rewrite Z.bits_0.
   destruct (Z_lt_ge_dec b 21) as [Y|Y].
   2:{ rewrite <- (Z.mod_small _ _ X),Z.mod_pow2_bits_high by lia. reflexivity. }
   set (n:=Z.to_nat b). assert (N:(n<21)%nat) by (unfold n;lia).
   specialize (proj1 (Forall_forall _ _) C n (proj2 (in_seq 21 0 n) ltac:(lia))) as [D O].
   fold q in D. set (a:=nth n addresses 0) in *.
   assert (Bound:0<=a<2^12).
   { assert (D0:forallb (fun z=> (0<=?z)&&(z<?2^12)) addresses=true) by reflexivity.
     rewrite forallb_forall in D0. specialize (D0 a (nth_In addresses 0 ltac:(exact N))).
     now rewrite andb_true_iff,Z.leb_le,Z.ltb_lt in D0. }
   assert (Ne:pick st 12 (t q 43 31)<>a).
   { intro Y0. apply A. rewrite Y0. exact (nth_In addresses 0 ltac:(exact N)). }
   assert (T:PhysicalGuard.read d st (id (probe i n)) false).
   { apply (compute _ _ H _ _ _ _ _ _ D). unfold ev,detect,RV.resize,RV.cast. cbn [evalExpr sfbits].
     unfold ev in F. rewrite F. set (v:=pick st 12 (t q 43 31)) in *.
     change (value 1 (Z.land ((Z.b2z ((v mod 2^12) =? (a mod 2^12)) mod 2) mod 2) 1)=value 1 0).
     now rewrite (Z.mod_small _ _ B),(Z.mod_small _ _ Bound),(proj2 (Z.eqb_neq _ _) Ne). }
   replace (Z.of_nat n) with b in O by (unfold n;lia).
   pose proof (extract st _ b 1 _ _ W L ltac:(lia) ltac:(lia) O) as Eq.
   rewrite <-Reclaim.extract by lia.
   change ((cut (contents st (terms i)) b 1=?1)=false).
   rewrite Eq. unfold word. rewrite (proj2 (PhysicalGuard.field _ _ _ _ T)). reflexivity. }
 apply (compute _ _ H _ _ _ _ _ _ R).
 unfold ev,RV.resize,RV.cast. cbn [evalExpr]. unfold ev in E. rewrite E,J,V. reflexivity.
Qed.
End PipelineIllegalBus.
