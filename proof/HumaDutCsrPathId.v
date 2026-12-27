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
Module CsrPathId.
Import ReadZero StqFastTypeTree StqFastTypeGate StqFastTypeEval GprLastImmPins.
Definition addr i:=nth i [
 L 135169 400 100; L 137663 401 30; L 140144 401 70; L 142678 401 110;
 L 145195 401 150; L 147752 401 190;L 150259 401 230;L 152751 401 270] (L 0 0 0).
Definition replicate12 e:=let w:=join 2 1 e e in let y:=join 4 2 w w in join 12 8 y (join 8 4 y y).
Definition wirebit q n:=tap_expr 1 (t q 43 n).
Definition lines i:=
 let p:=pin i in let x:=StqFastTypePins.port i in let q:=queue x in
 accept p=StqFastTypeTree.valid x /\
 drives (addr i) 12 (band (tap_expr 12 (t q 43 31)) (replicate12 (op (accept p)))) /\
 drives (t1 p) 1 (VExprBinOp VBinBOr (wirebit q 23) (wirebit q 24)) /\
 drives (csr_imm p) 1 (band (wirebit q 25) (op (t1 p))).
Lemma wired i : (i<8)%nat -> lines i.
Proof. intro I. do 8 (destruct i;[vm_compute;repeat constructor|]);lia. Qed.
Lemma fields d st i : observed d st -> (i<8)%nat ->
 let x:=StqFastTypePins.port i in let q:=queue x in let p:=pin i in
 let f:=pick st 3 (t q 43 23) in
 code st q=115 -> accepts st q=true -> CsrNormalImmediate.kind f ->
 word st (id (addr i))=pick st 12 (t q 43 31) /\
 word st (id (out p))=Z.b2z (4<=?f).
Proof.
 intros H I x q p f K Accepted F.
 destruct (StqFastTypePins.each _ I) as (Q & T & A & _). fold x q in Q,T,A.
 destruct (wired i I) as (Acc&Z0&G1&G2). fold x q p in Acc,Z0,G1,G2.
 destruct (verified i I) as (_&_&C&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Mux&_&Out&_).
 fold x q p in C,Mux,Out.
 assert (V:PhysicalGuard.read d st (id (valid x)) (accepts st q)).
 { destruct (good_tap d st H 1 (t q 43 10) ltac:(lia)
      ltac:(split;[exact Q|cbn [t offset size];lia])) as [K0 R].
   apply (compute _ _ H _ _ _ _ _ _ A). fold q.
   unfold ev,RV.resize,RV.cast,accepts in *. cbn [evalExpr sfbits]. rewrite R.
   destruct (bool1 _ K0) as [b Z]. rewrite Z. destruct b;reflexivity. }

 rewrite Accepted,<-Acc in V.
 split.
 - destruct (good_tap d st H 12 (t q 43 31) ltac:(lia)
     ltac:(split;[exact Q|cbn [t offset size];lia])) as [B D].
   refine (MatchFtqBus.same _ _ _ _ _ (conj B _)).
   apply (compute _ _ H _ _ _ _ _ _ Z0). apply Pack.resize_same;[lia|exact B|].
   unfold ev,band,replicate12,op,node,join,RV.cast. cbn [evalExpr sfbits].
   unfold ev in D. unfold PhysicalGuard.read in V. rewrite D,V.
   change (value 12 (Z.land ((pick st 12 (t q 43 31) mod 2^12) mod 2^12) (Z.ones 12)) =
     value 12 (pick st 12 (t q 43 31))).
   now rewrite Z.land_ones,!Z.mod_mod,(Z.mod_small _ _ B) by lia.
 - assert (U:atwidth (root (bits x)) 22).
   { destruct (bits x);cbn [tree root] in T |- *;
     [|destruct T as (_ & _ & _ & T)|destruct T as [_ [_ T]]];exact (width_of _ _ _ T). }
   assert (D:forall n,0<=n<3 -> ev d st (wirebit q (n+23))=value 1 (Z.b2z (Z.testbit f n))).
   { intros n N. apply (GprPositiveBit.tap d st H q 43 (n+23) _ Q ltac:(lia) ltac:(lia)).
     exact (eq_sym (StatusBits.field_bit (word st (id q)) 23 3 n ltac:(lia) N)). }
   assert (X:PhysicalGuard.read d st (id (t1 p)) (Z.testbit f 0 || Z.testbit f 1)).
   { apply (compute _ _ H _ _ _ _ _ _ G1).
     unfold ev,RV.resize,RV.cast. cbn [evalExpr sfbits]. fold (ev d st).
     change 23 with (0+23). change 24 with (1+23). rewrite (D 0 ltac:(lia)),(D 1 ltac:(lia)).
     destruct (Z.testbit f 0),(Z.testbit f 1);reflexivity. }
   pose proof (TrapLogic.band d st H _ _ _ _ _ _ _ G2 (D 2 ltac:(lia)) X) as W.
   assert (B:PhysicalGuard.read d st (id (csr_imm p)) (4<=?f)).
   { destruct F as [F|[F|[F|[F|[F|[F|[]]]]]]];rewrite <- F in W |- *;exact W. }
   assert (Check:control (row_at cells) q (Compare (csr p) 115)) by exact (conj eq_refl C).
   destruct (NpcDeepVector.gate _ _ H _ Q _ Check) as [b [R E]].
   specialize (E eq_refl). cbn [eligible] in E. rewrite K in E. subst b.
   pose proof (good_tap d st H 1 (t (root (bits x)) 22 12) ltac:(lia)
      ltac:(split;[exact U|cbn [t offset size];lia])) as Y.
   pose proof (LoadLogic.mux d st H _ _ _ 1 _ _ _ true _ _ Mux ltac:(lia) R (ReadTree.good_bit _ _ _ _ B) Y) as Z.
   pose proof (TrapLogic.band d st H _ _ _ _ _ (4<=?f) true Out (proj2 Z) V) as O.
   rewrite andb_true_r in O. unfold word. now rewrite (proj2 (PhysicalGuard.field _ _ _ _ O)).
Qed.
End CsrPathId.
