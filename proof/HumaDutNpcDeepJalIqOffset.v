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
From Huma Require Import HumaDutNpcDeepJalIqClass.
Module NpcDeepJalIqOffset.
Import MatchFtqBus.
Section Run.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation G:=(good d st).
Lemma stage x y b p: ArbBus.valid p -> ArbBus.width p=32 ->
 drives y 32 (VExprBinOp VBinBAnd (Arb.fill (op x)) (expr p)) ->
 PhysicalGuard.read d st (id x) b ->
 G 32 (op y) (if b then val st p else 0).
Proof.
 intros V W T B. pose proof (ArbBus.evaluate _ _ _ H V) as E. rewrite W in E.
 pose proof (ArbGate.expand d st (op x) b B) as D.
 assert (M:G 32 (Arb.fill (op x)) (if b then 2^32-1 else 0)).
 { split;[destruct b;lia|exact D]. }
 pose proof (wiring _ _ H _ _ _ _ _ _ T ltac:(lia)
   (clear_bits d st 32 ltac:(lia) _ _ _ _ M E)) as P.
 rewrite Z.land_comm in P.
 destruct b;[replace (2^32-1) with (Z.ones 32) in P by reflexivity;rewrite Z.land_ones,(Z.mod_small _ _ (proj1 E)) in P by lia|rewrite Z.land_0_r in P];exact P.
Qed.
Lemma decoded_offset l:0<=l<8 -> active st l -> raw st l mod 128=111 ->
 G 32 (op (imm (path l))) (NpcNextDirect.offset_j (raw st l)).
Proof.
 intros L V J. destruct (NpcDeepJalIqClass.jump _ _ H _ L V J) as [A [B _]].
 destruct (proj2 (check _ L)) as (T&U&M&_).
 destruct (shapes _ (proj2 (taps _ L))) as [X Y].
 pose proof (stage _ _ _ _ X eq_refl T A) as P.
 pose proof (stage _ _ _ _ Y eq_refl U B) as Q.
 rewrite NpcDeepJalIqPins.jump in P.
 exact (ExMulMask.merge d st H 32 _ _ _ (NpcNextDirect.offset_j (raw st l)) ltac:(lia) M P Q).
Qed.
Lemma address l:0<=l<8 ->
 G 32 (op (atpc (path l))) ((word st 160128+4*l) mod 2^32).
Proof.
 intro L. destruct (PhysicalPc.get d st H 160128 32 483 720 ltac:(vm_compute;auto)) as [X A].
 destruct (proj2 (check _ L)) as (_&_&_&_&T&_).
 split;[apply Z.mod_pos_bound;lia|]. apply (compute _ _ H _ _ _ _ _ _ T).
 unfold ev,node,RV.resize,RV.cast. cbn [evalExpr]. unfold rd in A. rewrite A.
 change (value 32 (Z.land (((word st 160128 mod 2^32+4*l mod 2^32) mod 2^32) mod 2^32) (Z.ones 32))
          = value 32 ((word st 160128+4*l) mod 2^32)).
 rewrite Z.land_ones,!Z.mod_mod,(Z.mod_small _ _ X),(Z.mod_small (4*l) (2^32)) by lia. reflexivity.
Qed.
Theorem direct l:0<=l<8 -> active st l -> raw st l mod 128=111 ->
 word st (key (cls l))=3 /\
 word st (key (target l))=(word st 160128+4*l+NpcNextDirect.offset_j (raw st l)) mod 2^32.
Proof.
 intros L V J. destruct (NpcDeepJalIqClass.jump _ _ H _ L V J) as [A [B C]]. split;[exact C|].
 destruct (proj2 (check _ L)) as (_&_&_&T&_&D&O).
 pose proof (CsrIrq.lor _ _ H _ _ _ _ _ true false T A B) as U.
 pose proof (Npc.add_ok _ _ H _ _ _ _ _ _ _ D (address _ L) (decoded_offset _ L V J)) as R.
 rewrite Z.add_mod_idemp_l in R by lia.
 exact (same d st _ _ _ (LoadLogic.mux _ _ H _ _ _ _ _ _ _ true _ 0 O ltac:(lia) U R
  ltac:(split;[lia|reflexivity]))).
Qed.
End Run.
End NpcDeepJalIqOffset.
