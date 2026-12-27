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
Module PipelineSeipRaw.
Import ReadZero StqFastTypeTree StqFastTypeGate StqFastTypeEval GprLastImmPins CsrPathId.
Import CsrPathMark.
Lemma raw_type d st i:observed d st -> (i<8)%nat ->
 let x:=StqFastTypePins.port i in let q:=queue x in let p:=pin i in
 let f:=pick st 3 (t q 43 23) in code st q=115 -> (Z.testbit f 0 || Z.testbit f 1)=true ->
 PhysicalGuard.read d st (id (snd (mark i))) true -> accepts st q=true ->
 word st (id (raw x))=7.
Proof.
 intros H I x q p f Opcode Low Known Good.
 destruct (pinout _ I) as (Member&Pair&A&Check). fold x in Check.
 destruct (StqFastTypePins.each _ I) as (Q & T & A0 & D0 & _). fold x q in Q,T,A0,D0.
 destruct (wired i I) as (_&_&G1&_). fold x q p in G1.
   assert (D:forall n,0<=n<3 -> ev d st (wirebit q (n+23))=value 1 (Z.b2z (Z.testbit f n))).
   { intros n N. apply (GprPositiveBit.tap d st H q 43 (n+23) _ Q ltac:(lia) ltac:(lia)).
     exact (eq_sym (StatusBits.field_bit (word st (id q)) 23 3 n ltac:(lia) N)). }
   assert (X:PhysicalGuard.read d st (id (t1 p)) (Z.testbit f 0 || Z.testbit f 1)).
   { apply (compute _ _ H _ _ _ _ _ _ G1).
     unfold ev,RV.resize,RV.cast. cbn [evalExpr sfbits]. fold (ev d st).
     change 23 with (0+23). change 24 with (1+23). rewrite (D 0 ltac:(lia)),(D 1 ltac:(lia)).
     destruct (Z.testbit f 0),(Z.testbit f 1);reflexivity. }


 rewrite Low in X.
 destruct (GprLastImmPins.verified i I) as (_&_&C&Pair1&_).
 pose proof (CsrPathMark.control d st H q _ Q C Opcode) as On.
 pose proof (TrapLogic.band d st H _ _ _ _ _ true true Pair1 On X) as PairOn.

 pose proof (TrapLogic.band d st H _ _ _ _ _ true true Pair PairOn Known) as High.
 destruct (PipelineSeipVector.pins _ I) as [Inv [Cert Value]]. fold x p in Inv,Cert,Value.
 assert (Off:PhysicalGuard.read d st (id (t2 p)) false).
 { apply (compute _ _ H _ _ _ _ _ _ Inv). fold p in Inv. unfold ev,op,node,RV.resize,RV.cast. cbn [evalExpr sfbits].
   unfold PhysicalGuard.read in X. rewrite X. reflexivity. }
 destruct (PipelineSeipVector.vector _ _ d st H q Q Opcode Off High _ T) as (z & P & O).
 specialize (O Cert). rewrite Value in O.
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
      ltac:(split;[exact Q|cbn [t offset size];lia])) as [K0 R].
   apply (compute _ _ H _ _ _ _ _ _ A0). fold q.
   unfold ev,RV.resize,RV.cast,accepts in *. cbn [evalExpr sfbits]. rewrite R.
   destruct (bool1 _ K0) as [b Z]. rewrite Z. destruct b;reflexivity. }
 assert (M:good d st 5 (op (raw x)) (if accepts st q then upper z else 0)).
 { split;[destruct (accepts _ _);lia|].
   apply (compute _ _ H _ _ _ _ _ _ D0).
   apply Pack.resize_same;[lia|destruct (accepts _ _);lia|].
   unfold ev,band,repeat5,op,join,node,RV.cast. cbn [evalExpr sfbits].
   unfold ev in G. unfold PhysicalGuard.read in V. rewrite G,V.
   destruct (accepts st q).
   - change (value 5 (Z.land (upper z mod 2^5 mod 2^5) (Z.ones 5))=value 5 (upper z)).
     now rewrite Z.land_ones,!Z.mod_mod,(Z.mod_small _ _ B) by lia.
   - change (value 5 (Z.land (upper z mod 2^5 mod 2^5) 0)=value 5 0). now rewrite Z.land_0_r. }

 pose proof (MatchFtqBus.same _ _ _ _ _ M) as J0. now rewrite Good,O in J0.
Qed.
End PipelineSeipRaw.
