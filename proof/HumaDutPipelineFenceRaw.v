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
From Huma Require Import HumaDutPipelineFenceVector.
Module PipelineFenceRaw.
Import ReadZero StqFastTypeTree StqFastTypeGate StqFastTypeEval PipelineFenceVector.
Definition classify f:=if f=?1 then 13 else 8.
Lemma raw_type d st i:observed d st -> (i<8)%nat ->
 let x:=StqFastTypePins.port i in let q:=queue x in
 let f:=pick st 3 (t q 43 23) in code st q=15 -> accepts st q=true ->
 word st (id (raw x))=classify f.
Proof.
 intros H I x q f Opcode Good.
 destruct (StqFastTypePins.each _ I) as (Q & T & A0 & D0 & _). fold x q in Q,T,A0,D0.
 destruct (verified _ I) as (Cmp&Ne&Eq&And0&And1&Cert0&Val0&Cert1&Val1).
 set (p:=pins i) in *. fold x q in Cmp,Ne,Eq,Cert0,Val0,Cert1,Val1.
 assert (C:PhysicalGuard.read d st (id (cmp p)) true).
 { destruct (good_tap d st H 7 (t q 43 11) ltac:(lia)
    ltac:(split;[exact Q|cbn [t offset size];lia])) as [V F].
   fold (code st q) in F. rewrite Opcode in F. apply (compute _ _ H _ _ _ _ _ _ Cmp).
   unfold ev,test,RV.resize,RV.cast. cbn [evalExpr sfbits]. unfold ev in F. rewrite F. reflexivity. }
 destruct (good_tap d st H 3 (t q 43 23) ltac:(lia)
    ltac:(split;[exact Q|cbn [t offset size];lia])) as [V F].
 fold f in F,V.
 assert (B:PhysicalGuard.read d st (id (neq p)) (negb (f=?1))).
 { apply (compute _ _ H _ _ _ _ _ _ Ne).
   unfold ev,RV.resize,RV.cast. cbn [evalExpr sfbits]. unfold ev in F. rewrite F.
   assert (W:f=0 \/ f=1 \/ f=2 \/ f=3 \/ f=4 \/ f=5 \/ f=6 \/ f=7) by lia;destruct W as [->|[->|[->|[->|[->|[->|[->| ->]]]]]]];reflexivity. }
 assert (E0:PhysicalGuard.read d st (id (eq1 p)) (f=?1)).
 { apply (compute _ _ H _ _ _ _ _ _ Eq).
   unfold ev,RV.resize,RV.cast. cbn [evalExpr sfbits]. unfold ev in F. rewrite F.
   assert (W:f=0 \/ f=1 \/ f=2 \/ f=3 \/ f=4 \/ f=5 \/ f=6 \/ f=7) by lia;destruct W as [->|[->|[->|[->|[->|[->|[->| ->]]]]]]];reflexivity. }
 pose proof (TrapLogic.band d st H _ _ _ _ _ true (negb (f=?1)) And0 C B) as Low.
 pose proof (TrapLogic.band d st H _ _ _ _ _ true (f=?1) And1 C E0) as High.
 assert (Vec:exists z,good d st 22 (op (root (bits x))) z /\ upper z=classify f).
 { unfold classify. destruct (f=?1).
   - destruct (vector _ _ d st H q Q Opcode Low High _ T) as (z & P & O).
     exists z. exact (conj P (eq_trans (O Cert1) Val1)).
   - destruct (vector _ _ d st H q Q Opcode High Low _ T) as (z & P & O).
     exists z. exact (conj P (eq_trans (O Cert0) Val0)). }
 clear V B. destruct Vec as (z&P&O).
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
End PipelineFenceRaw.
