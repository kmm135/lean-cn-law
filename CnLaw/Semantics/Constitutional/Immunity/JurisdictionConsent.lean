import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国外国国家豁免法》第3、4、5、6、9条的管辖豁免边界

2023-09-01 通过并公布，2024-01-01 施行。
https://www.mfa.gov.cn/wjb_673085/zfxxgk_674865/zcfg/fl/202309/t20230901_11137076.shtml

第3条确立管辖豁免原则及本法另有规定的例外通道；第4条明示接受管辖的五类方式
（第五项为开放列举）；第5条第一款四类拟制接受情形与第二款补救窗口；第6条三类
不视为接受管辖的边界；第9条境内相关行为侵权赔偿诉讼的例外。

各模型结论值均指**该条自身规范结论**的状态：established 为该条结论成立，
negated 为该条结论被否定，undetermined 为事实或适用前提未决。第5条第二款的
两种读法并行建模并比较分歧点。事实与行为定性均须另核，未决不作否定使用。
-/
namespace CnLaw.Semantics.Constitutional.Immunity.JurisdictionConsent
open CnLaw CnLaw.Organization

/-- 适用条件已核实时输出条内判断，否则保持未决。 -/
@[legal_auxiliary "通用适用门：适用条件未核实时不输出任何条内结论"]
def gate (scope result : FactStatus) : FactStatus :=
  if scope = .established then result else .undetermined

@[legal_auxiliary "适用门的三值展开：仅适用条件成立时输出条内结论"]
private theorem gate_eq_established_iff (scope result : FactStatus) :
    gate scope result = .established ↔ scope = .established ∧ result = .established := by
  cases scope <;> cases result <;> simp [gate]

@[legal_auxiliary "适用门的三值展开：适用条件成立与否决定否定结论"]
private theorem gate_eq_negated_iff (scope result : FactStatus) :
    gate scope result = .negated ↔ scope = .established ∧ result = .negated := by
  cases scope <;> cases result <;> simp [gate]

@[legal_auxiliary "适用门的三值展开：适用条件未成立时为未决"]
private theorem gate_eq_undetermined_iff (scope result : FactStatus) :
    gate scope result = .undetermined ↔ scope ≠ .established ∨ result = .undetermined := by
  cases scope <;> cases result <;> simp [gate]

@[legal_auxiliary "五路三值析取的成立条件展开"]
private theorem any5_eq_established_iff (a b c d e : FactStatus) :
    FactStatus.any [a, b, c, d, e] = .established ↔
      a = .established ∨ b = .established ∨ c = .established ∨
        d = .established ∨ e = .established := by
  simp [FactStatus.any, FactStatus.or_eq_established_iff]

@[legal_auxiliary "五路三值析取的否定条件展开：全部否定才得到否定"]
private theorem any5_eq_negated_iff (a b c d e : FactStatus) :
    FactStatus.any [a, b, c, d, e] = .negated ↔
      a = .negated ∧ b = .negated ∧ c = .negated ∧
        d = .negated ∧ e = .negated := by
  simp [FactStatus.any, FactStatus.or_eq_negated_iff]

@[legal_auxiliary "五路三值析取的未决条件展开：无成立且至少一项未决"]
private theorem any5_eq_undetermined_iff (a b c d e : FactStatus) :
    FactStatus.any [a, b, c, d, e] = .undetermined ↔
      a ≠ .established ∧ b ≠ .established ∧ c ≠ .established ∧
        d ≠ .established ∧ e ≠ .established ∧
        (a = .undetermined ∨ b = .undetermined ∨ c = .undetermined ∨
          d = .undetermined ∨ e = .undetermined) := by
  simp [FactStatus.any, FactStatus.or_eq_undetermined_iff]
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

@[legal_auxiliary "四路三值析取的成立条件展开"]
private theorem any4_eq_established_iff (a b c d : FactStatus) :
    FactStatus.any [a, b, c, d] = .established ↔
      a = .established ∨ b = .established ∨ c = .established ∨ d = .established := by
  simp [FactStatus.any, FactStatus.or_eq_established_iff]

@[legal_auxiliary "四路三值析取的否定条件展开：全部否定才得到否定"]
private theorem any4_eq_negated_iff (a b c d : FactStatus) :
    FactStatus.any [a, b, c, d] = .negated ↔
      a = .negated ∧ b = .negated ∧ c = .negated ∧ d = .negated := by
  simp [FactStatus.any, FactStatus.or_eq_negated_iff]

@[legal_auxiliary "四路三值析取的未决条件展开：无成立且至少一项未决"]
private theorem any4_eq_undetermined_iff (a b c d : FactStatus) :
    FactStatus.any [a, b, c, d] = .undetermined ↔
      a ≠ .established ∧ b ≠ .established ∧ c ≠ .established ∧ d ≠ .established ∧
        (a = .undetermined ∨ b = .undetermined ∨ c = .undetermined ∨ d = .undetermined) := by
  simp [FactStatus.any, FactStatus.or_eq_undetermined_iff]
  cases a <;> cases b <;> cases c <;> cases d <;> decide

@[legal_auxiliary "三路三值析取的成立条件展开"]
private theorem any3_eq_established_iff (a b c : FactStatus) :
    FactStatus.any [a, b, c] = .established ↔
      a = .established ∨ b = .established ∨ c = .established := by
  simp [FactStatus.any, FactStatus.or_eq_established_iff]

@[legal_auxiliary "三路三值析取的否定条件展开：全部否定才得到否定"]
private theorem any3_eq_negated_iff (a b c : FactStatus) :
    FactStatus.any [a, b, c] = .negated ↔
      a = .negated ∧ b = .negated ∧ c = .negated := by
  simp [FactStatus.any, FactStatus.or_eq_negated_iff]

@[legal_auxiliary "三路三值析取的未决条件展开：无成立且至少一项未决"]
private theorem any3_eq_undetermined_iff (a b c : FactStatus) :
    FactStatus.any [a, b, c] = .undetermined ↔
      a ≠ .established ∧ b ≠ .established ∧ c ≠ .established ∧
        (a = .undetermined ∨ b = .undetermined ∨ c = .undetermined) := by
  simp [FactStatus.any, FactStatus.or_eq_undetermined_iff]
  cases a <;> cases b <;> cases c <;> decide

/-! ## 第三条：管辖豁免原则与例外通道 -/

@[legal_model] def defaultImmunity : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_052", "2024-01-01"⟩ 3 "1"
       "外国国家及其财产在中华人民共和国的法院享有管辖豁免，本法另有规定的除外。"
     methods := [.literal]
     conclusion := "豁免为默认规则：本法其他条文未设例外时豁免成立（established），例外成立时豁免被否定（negated）。"
     scopeNote := "限中华人民共和国的法院的管辖豁免，不预断执行豁免及其他法域。"
     externalFacts := ["本法其他条文是否设立例外、该例外是否适用于本案。"] },
   fun otherProvision => otherProvision.not⟩

theorem default_immunity_established_iff (o : FactStatus) :
    defaultImmunity.expected o = .established ↔ o = .negated :=
  FactStatus.not_eq_established_iff o

theorem default_immunity_negated_iff (o : FactStatus) :
    defaultImmunity.expected o = .negated ↔ o = .established :=
  FactStatus.not_eq_negated_iff o

theorem default_immunity_undetermined_iff (o : FactStatus) :
    defaultImmunity.expected o = .undetermined ↔ o = .undetermined :=
  FactStatus.not_eq_undetermined_iff o

/-! ## 第四条：明示接受管辖的五类方式 -/

/-- 明示方式的类型。第五项是开放列举的残余项，保留原文开放性。 -/
@[legal_model, legal_non_action] inductive ExpressMode where
  | treaty | writtenAgreement | courtDocument | diplomaticChannel | otherExpress
  deriving DecidableEq, Repr

@[legal_model] def expressModes : LegalModel (List ExpressMode) :=
  ⟨{ source := .inEdition ⟨"cn_02_052", "2024-01-01"⟩ 4 "1"
       "外国国家通过下列方式之一明示就特定事项或者案件接受中华人民共和国的法院管辖的，对于就该事项或者案件提起的诉讼，该外国国家在中华人民共和国的法院不享有管辖豁免：（一）国际条约；（二）书面协议；（三）向处理案件的中华人民共和国的法院提交书面文件；（四）通过外交渠道等方式向中华人民共和国提交书面文件；（五）其他明示接受中华人民共和国的法院管辖的方式。"
     methods := [.literal]
     conclusion := "五类明示方式择一即属明示接受管辖；第五项为开放列举的残余项。"
     scopeNote := "只固定原文五类词项及第五项开放列举结构，方式是否成立另核。"
     externalFacts := ["各方式是否成立、是否针对特定事项或者案件。"] },
   [.treaty, .writtenAgreement, .courtDocument, .diplomaticChannel, .otherExpress]⟩

@[legal_model] def expressModeMapping : LegalModel.EnumerationMapping expressModes :=
  { entries := [("国际条约", [.treaty]), ("书面协议", [.writtenAgreement]),
                ("向处理案件的中华人民共和国的法院提交书面文件", [.courtDocument]),
                ("通过外交渠道等方式向中华人民共和国提交书面文件", [.diplomaticChannel]),
                ("其他明示接受中华人民共和国的法院管辖的方式", [.otherExpress])] }

/-- 第五项为开放列举：未列明的明示方式归于 otherExpress，列举不收窄。 -/
@[legal_auxiliary "第五项开放列举的残余语义：未列明的明示方式归于 otherExpress，不因列举收窄"]
theorem express_open_ended (m : FactStatus) (f : ExpressMode → FactStatus)
    (hOther : m = f .otherExpress) :
    FactStatus.any [f .treaty, f .writtenAgreement, f .courtDocument,
      f .diplomaticChannel, m] =
      FactStatus.any [f .treaty, f .writtenAgreement, f .courtDocument,
        f .diplomaticChannel, f .otherExpress] := by
  simp only [hOther]

@[legal_model] def expressConsent : LegalModel
    (FactStatus → FactStatus → (ExpressMode → FactStatus) → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_052", "2024-01-01"⟩ 4 "1"
       "外国国家通过下列方式之一明示就特定事项或者案件接受中华人民共和国的法院管辖的，对于就该事项或者案件提起的诉讼，该外国国家在中华人民共和国的法院不享有管辖豁免："
     methods := [.literal]
     supporting := [⟨.inEdition ⟨"cn_02_052", "2024-01-01"⟩ 4 "1.1"
       "（一）国际条约；", .relatedProvision, "明示方式之一。"⟩,
       ⟨.inEdition ⟨"cn_02_052", "2024-01-01"⟩ 4 "1.2"
       "（二）书面协议；", .relatedProvision, "明示方式之二。"⟩,
       ⟨.inEdition ⟨"cn_02_052", "2024-01-01"⟩ 4 "1.3"
       "（三）向处理案件的中华人民共和国的法院提交书面文件；", .relatedProvision, "明示方式之三。"⟩,
       ⟨.inEdition ⟨"cn_02_052", "2024-01-01"⟩ 4 "1.4"
       "（四）通过外交渠道等方式向中华人民共和国提交书面文件；", .relatedProvision, "明示方式之四。"⟩,
       ⟨.inEdition ⟨"cn_02_052", "2024-01-01"⟩ 4 "1.5"
       "（五）其他明示接受中华人民共和国的法院管辖的方式。", .relatedProvision, "明示方式之五，开放列举的残余项。"⟩]
     conclusion := "诉讼就该事项或者案件提起且五类明示方式择一成立时，该外国国家不享有管辖豁免（established）。"
     scopeNote := "限明示接受，拟制接受见第五条；不预断方式的有效性与范围解释。"
     assumptions := ["「就该事项或者案件提起的诉讼」与说接受的事项对应性须单独核定。"]
     externalFacts := ["各方式是否成立、是否针对特定事项或者案件、起诉是否对应同一事项或案件。"] },
   fun particular scope mode =>
     gate scope (particular.and (FactStatus.any
       [mode .treaty, mode .writtenAgreement, mode .courtDocument,
        mode .diplomaticChannel, mode .otherExpress]))⟩

theorem express_consent_established_iff (p s : FactStatus) (f : ExpressMode → FactStatus) :
    expressConsent.expected p s f = .established ↔
      s = .established ∧ p = .established ∧
        (f .treaty = .established ∨ f .writtenAgreement = .established ∨
          f .courtDocument = .established ∨ f .diplomaticChannel = .established ∨
          f .otherExpress = .established) := by
  simp only [expressConsent, gate_eq_established_iff, FactStatus.and_eq_established_iff,
    any5_eq_established_iff]

theorem express_consent_negated_iff (p s : FactStatus) (f : ExpressMode → FactStatus) :
    expressConsent.expected p s f = .negated ↔
      s = .established ∧
        (p = .negated ∨
          (f .treaty = .negated ∧ f .writtenAgreement = .negated ∧
            f .courtDocument = .negated ∧ f .diplomaticChannel = .negated ∧
            f .otherExpress = .negated)) := by
  simp only [expressConsent, gate_eq_negated_iff, FactStatus.and_eq_negated_iff,
    any5_eq_negated_iff]

theorem express_consent_undetermined_iff (p s : FactStatus) (f : ExpressMode → FactStatus) :
    expressConsent.expected p s f = .undetermined ↔
      s ≠ .established ∨
        (p = .undetermined ∧
          FactStatus.any [f .treaty, f .writtenAgreement, f .courtDocument,
            f .diplomaticChannel, f .otherExpress] ≠ .negated) ∨
        (p ≠ .negated ∧
          FactStatus.any [f .treaty, f .writtenAgreement, f .courtDocument,
            f .diplomaticChannel, f .otherExpress] = .undetermined) := by
  simp only [expressConsent, gate_eq_undetermined_iff, FactStatus.and_eq_undetermined_iff]

/-! ## 第五条第一款：拟制接受管辖的四类情形 -/

/-- 第5条第一款：四类拟制接受情形。第二项以参加诉讼为共同前提，答辩与反诉为择一。 -/
@[legal_model] def deemedConsent : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_052", "2024-01-01"⟩ 5 "1"
       "外国国家有下列情形之一的，视为就特定事项或者案件接受中华人民共和国的法院管辖："
     methods := [.literal]
     supporting := [⟨.inEdition ⟨"cn_02_052", "2024-01-01"⟩ 5 "1.1"
       "（一）作为原告向中华人民共和国的法院提起诉讼；", .relatedProvision, "情形之一。"⟩,
       ⟨.inEdition ⟨"cn_02_052", "2024-01-01"⟩ 5 "1.2"
       "（二）作为被告参加中华人民共和国的法院受理的诉讼，并就案件实体问题答辩或者提出反诉；", .relatedProvision, "情形之二：参加诉讼为共同前提，答辩与反诉择一。"⟩,
       ⟨.inEdition ⟨"cn_02_052", "2024-01-01"⟩ 5 "1.3"
       "（三）作为第三人参加中华人民共和国的法院受理的诉讼；", .relatedProvision, "情形之三。"⟩,
       ⟨.inEdition ⟨"cn_02_052", "2024-01-01"⟩ 5 "1.4"
       "（四）在中华人民共和国的法院作为原告提起诉讼或者作为第三人提出诉讼请求时，由于与该起诉或者该诉讼请求相同的法律关系或者事实被提起反诉。", .relatedProvision, "情形之四：相同法律关系或者事实的反诉为独立参数。"⟩]
     conclusion := "四类情形成立任一即视为就特定事项或者案件接受管辖（established）。"
     scopeNote := "第二款为第二项情形提供补救窗口，另见 reliefReading1、reliefReading2。"
     assumptions := ["第二项拆为参加诉讼与实体答辩或者反诉的合取；第四项的相同法律关系或者事实作为独立参数传入。"]
     externalFacts := ["各项情形事实、诉讼是否针对特定事项或者案件。"] },
   fun scope plaintiff participate answer counterclaim thirdParty sameBasisCounterclaim =>
     gate scope (FactStatus.any
       [plaintiff,
        participate.and (answer.or counterclaim),
        thirdParty,
        sameBasisCounterclaim])⟩

theorem deemed_consent_established_iff (s pl pa an cc tp sb : FactStatus) :
    deemedConsent.expected s pl pa an cc tp sb = .established ↔
      s = .established ∧
        (pl = .established ∨
          (pa = .established ∧ (an = .established ∨ cc = .established)) ∨
          tp = .established ∨ sb = .established) := by
  simp only [deemedConsent, gate_eq_established_iff, any4_eq_established_iff,
    FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

theorem deemed_consent_negated_iff (s pl pa an cc tp sb : FactStatus) :
    deemedConsent.expected s pl pa an cc tp sb = .negated ↔
      s = .established ∧ pl = .negated ∧
        (pa = .negated ∨ (an = .negated ∧ cc = .negated)) ∧
        tp = .negated ∧ sb = .negated := by
  simp only [deemedConsent, gate_eq_negated_iff, any4_eq_negated_iff,
    FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

theorem deemed_consent_undetermined_iff (s pl pa an cc tp sb : FactStatus) :
    deemedConsent.expected s pl pa an cc tp sb = .undetermined ↔
      s ≠ .established ∨
        (pl ≠ .established ∧ (pa.and (an.or cc)) ≠ .established ∧
          tp ≠ .established ∧ sb ≠ .established ∧
          (pl = .undetermined ∨ (pa.and (an.or cc)) = .undetermined ∨
            tp = .undetermined ∨ sb = .undetermined)) := by
  simp only [deemedConsent, gate_eq_undetermined_iff, any4_eq_undetermined_iff]

/-! ## 第五条第二款：主张豁免的补救窗口与两种读法 -/

/-- 读法一：补救窗口仅及于实体答辩，合理时间为资格要件。 -/
@[legal_model] def reliefReading1 : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_052", "2024-01-01"⟩ 5 "2"
       "外国国家有前款第二项规定的情形，但能够证明其作出上述答辩之前不可能知道有可主张豁免的事实的，可以在知道或者应当知道该事实后的合理时间内主张管辖豁免。"
     methods := [.literal]
     conclusion := "前款第二项情形成立、作出实体答辩前不可能知道可主张豁免的事实且在合理时间内主张时，补救成立（established）。"
     scopeNote := "本读法将「上述答辩」限读为就案件实体问题答辩，合理时间作资格要件；比较读法，不判司法解释立场。"
     assumptions := ["「上述答辩」仅指就案件实体问题答辩；反诉触发而实体答辩被否定时无补救。",
       "不可能知道与合理时间均为补救成立的要件。"]
     externalFacts := ["是否属于前款第二项情形、作出答辩前是否不可能知道可主张豁免的事实、是否在知道或者应当知道后的合理时间内主张。"] },
   fun participate answer counterclaim impossible withinTime =>
     gate (participate.and (answer.or counterclaim))
       ((answer.and impossible).and withinTime)⟩

/-- 读法二：补救窗口及于第二项全部情形；合理时间作程序指引。 -/
@[legal_model] def reliefReading2 : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_052", "2024-01-01"⟩ 5 "2"
       "外国国家有前款第二项规定的情形，但能够证明其作出上述答辩之前不可能知道有可主张豁免的事实的，可以在知道或者应当知道该事实后的合理时间内主张管辖豁免。"
     methods := [.literal]
     conclusion := "前款第二项任一情形成立且作出答辩前不可能知道可主张豁免的事实时，补救成立（established）。"
     scopeNote := "本读法将「上述答辩」及于反诉触发情形，合理时间作程序指引；比较读法，不判司法解释立场。"
     assumptions := ["「上述答辩」及于第二项全部情形；合理时间不影响补救成立。"]
     externalFacts := ["是否属于前款第二项情形、作出答辩前是否不可能知道可主张豁免的事实。"] },
   fun participate answer counterclaim impossible _withinTime =>
     gate (participate.and (answer.or counterclaim)) impossible⟩

theorem relief_reading1_established_iff (pa an cc imp wt : FactStatus) :
    reliefReading1.expected pa an cc imp wt = .established ↔
      pa = .established ∧ an = .established ∧ imp = .established ∧ wt = .established := by
  simp only [reliefReading1, gate_eq_established_iff, FactStatus.and_eq_established_iff,
    FactStatus.or_eq_established_iff]
  constructor
  · intro h
    exact ⟨h.1.1, h.2.1.1, h.2.1.2, h.2.2⟩
  · intro h
    exact ⟨⟨h.1, Or.inl h.2.1⟩, ⟨h.2.1, h.2.2.1⟩, h.2.2.2⟩

theorem relief_reading2_established_iff (pa an cc imp wt : FactStatus) :
    reliefReading2.expected pa an cc imp wt = .established ↔
      pa = .established ∧ (an = .established ∨ cc = .established) ∧ imp = .established := by
  simp only [reliefReading2, gate_eq_established_iff, FactStatus.and_eq_established_iff,
    FactStatus.or_eq_established_iff]
  constructor
  · intro h
    exact ⟨h.1.1, h.1.2, h.2⟩
  · intro h
    exact ⟨⟨h.1, h.2.1⟩, h.2.2⟩

/-- 两种读法的分歧点：反诉触发、实体答辩被否定且不可能知道成立时，读法一否定补救，读法二肯定补救。 -/
theorem relief_readings_diverge :
    reliefReading1.expected .established .negated .established .established .established = .negated ∧
      reliefReading2.expected .established .negated .established .established .established = .established := by
  decide

/-- 前款第二项情形未成立时，两读法均保持未决而不输出否定。 -/
theorem relief_outside_undetermined (pa an cc imp wt : FactStatus)
    (h : (pa.and (an.or cc)) ≠ .established) :
    reliefReading1.expected pa an cc imp wt = .undetermined ∧
      reliefReading2.expected pa an cc imp wt = .undetermined := by
  simp [reliefReading1, reliefReading2, gate, h]

/-! ## 第六条：不视为接受管辖的三类情形 -/

/-- 不视为接受的三类情形类型。 -/
@[legal_model, legal_non_action] inductive NonDeemedMode where
  | immunityPlea | representativeTestimony | agreedChineseLaw
  deriving DecidableEq, Repr

@[legal_model] def nonDeemedModes : LegalModel (List NonDeemedMode) :=
  ⟨{ source := .inEdition ⟨"cn_02_052", "2024-01-01"⟩ 6 "1"
       "外国国家有下列情形之一的，不视为接受中华人民共和国的法院管辖：（一）仅为主张豁免而应诉答辩；（二）外国国家的代表在中华人民共和国的法院出庭作证；（三）同意在特定事项或者案件中适用中华人民共和国的法律。"
     methods := [.literal]
     conclusion := "三类情形择一即不视为接受管辖；第一项限「仅为主张豁免」。"
     scopeNote := "本条界定拟制接受的边界，不规定何种情形构成接受管辖。"
     externalFacts := ["各项情形是否成立。"] },
   [.immunityPlea, .representativeTestimony, .agreedChineseLaw]⟩

@[legal_model] def nonDeemedModeMapping : LegalModel.EnumerationMapping nonDeemedModes :=
  { entries := [("仅为主张豁免而应诉答辩", [.immunityPlea]),
                ("外国国家的代表在中华人民共和国的法院出庭作证", [.representativeTestimony]),
                ("同意在特定事项或者案件中适用中华人民共和国的法律", [.agreedChineseLaw])] }

@[legal_model] def noDeemedConsent : LegalModel
    (FactStatus → (NonDeemedMode → FactStatus) → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_052", "2024-01-01"⟩ 6 "1"
       "外国国家有下列情形之一的，不视为接受中华人民共和国的法院管辖："
     methods := [.literal]
     supporting := [⟨.inEdition ⟨"cn_02_052", "2024-01-01"⟩ 6 "1.1"
       "（一）仅为主张豁免而应诉答辩；", .relatedProvision, "情形之一；「仅为」排除其他目的的应诉答辩。"⟩,
       ⟨.inEdition ⟨"cn_02_052", "2024-01-01"⟩ 6 "1.2"
       "（二）外国国家的代表在中华人民共和国的法院出庭作证；", .relatedProvision, "情形之二。"⟩,
       ⟨.inEdition ⟨"cn_02_052", "2024-01-01"⟩ 6 "1.3"
       "（三）同意在特定事项或者案件中适用中华人民共和国的法律。", .relatedProvision, "情形之三。"⟩]
     conclusion := "三类情形成立任一即不视为接受管辖（established）。"
     scopeNote := "本条为拟制接受的边界：三类情形均不成立时（negated）仅表示本条不适用，不当然等于视为接受，拟制接受仍按第五条另行判断。"
     assumptions := ["三类情形并行，不预断与第四、五条的关系。"]
     externalFacts := ["各项情形是否成立。"] },
   fun scope mode =>
     gate scope (FactStatus.any
       [mode .immunityPlea, mode .representativeTestimony, mode .agreedChineseLaw])⟩

theorem no_deemed_established_iff (s : FactStatus) (f : NonDeemedMode → FactStatus) :
    noDeemedConsent.expected s f = .established ↔
      s = .established ∧
        (f .immunityPlea = .established ∨ f .representativeTestimony = .established ∨
          f .agreedChineseLaw = .established) := by
  simp only [noDeemedConsent, gate_eq_established_iff, any3_eq_established_iff]

theorem no_deemed_negated_iff (s : FactStatus) (f : NonDeemedMode → FactStatus) :
    noDeemedConsent.expected s f = .negated ↔
      s = .established ∧ f .immunityPlea = .negated ∧
        f .representativeTestimony = .negated ∧ f .agreedChineseLaw = .negated := by
  simp only [noDeemedConsent, gate_eq_negated_iff, any3_eq_negated_iff]

theorem no_deemed_undetermined_iff (s : FactStatus) (f : NonDeemedMode → FactStatus) :
    noDeemedConsent.expected s f = .undetermined ↔
      s ≠ .established ∨
        (f .immunityPlea ≠ .established ∧ f .representativeTestimony ≠ .established ∧
          f .agreedChineseLaw ≠ .established ∧
          (f .immunityPlea = .undetermined ∨ f .representativeTestimony = .undetermined ∨
            f .agreedChineseLaw = .undetermined)) := by
  simp only [noDeemedConsent, gate_eq_undetermined_iff, any3_eq_undetermined_iff]

/-! ## 第九条：境内相关行为侵权赔偿诉讼的例外 -/

/-- 第9条：境内相关行为造成人身伤害、死亡或者动产、不动产损失的赔偿诉讼例外。
单一前置要件「在中华人民共和国领域内的相关行为」与四类损害析取。 -/
@[legal_model] def tortLiability : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_052", "2024-01-01"⟩ 9 "1"
       "对于外国国家在中华人民共和国领域内的相关行为造成人身伤害、死亡或者造成动产、不动产损失引起的赔偿诉讼，该外国国家在中华人民共和国的法院不享有管辖豁免。"
     methods := [.literal]
     conclusion := "境内相关行为成立且四类损害任一成立时，该外国国家不享有管辖豁免（established）。"
     scopeNote := "「相关行为」的界定留待个案审查，不预设；赔偿诉讼范围以原文所列损害为限。"
     externalFacts := ["相关行为是否发生在中华人民共和国领域内、是否属于「相关行为」、损害类型、诉讼是否为赔偿诉讼。"] },
   fun inChinaRelated personalInjury death movableLoss immovableLoss =>
     gate inChinaRelated
       (FactStatus.any [personalInjury, death, movableLoss, immovableLoss])⟩

theorem tort_liability_established_iff (t pi d m r : FactStatus) :
    tortLiability.expected t pi d m r = .established ↔
      t = .established ∧
        (pi = .established ∨ d = .established ∨ m = .established ∨ r = .established) := by
  simp only [tortLiability, gate_eq_established_iff, any4_eq_established_iff]

theorem tort_liability_negated_iff (t pi d m r : FactStatus) :
    tortLiability.expected t pi d m r = .negated ↔
      t = .established ∧ pi = .negated ∧ d = .negated ∧
        m = .negated ∧ r = .negated := by
  simp only [tortLiability, gate_eq_negated_iff, any4_eq_negated_iff]

theorem tort_liability_undetermined_iff (t pi d m r : FactStatus) :
    tortLiability.expected t pi d m r = .undetermined ↔
      t ≠ .established ∨
        (pi ≠ .established ∧ d ≠ .established ∧ m ≠ .established ∧ r ≠ .established ∧
          (pi = .undetermined ∨ d = .undetermined ∨ m = .undetermined ∨ r = .undetermined)) := by
  simp only [tortLiability, gate_eq_undetermined_iff, any4_eq_undetermined_iff]

/-! ## 跨条对照与法源位置锁定 -/

-- 第4条明示接受与第9条境内侵权例外要件不同：明示方式俱全不入第9条的境内要件。
example :
    expressConsent.expected .established .established (fun _ => .established) = .established ∧
      tortLiability.expected .undetermined .negated .negated .negated .negated = .undetermined := by
  decide

-- 第6条不视为接受不推翻第4条明示接受的事实认定。
example :
    noDeemedConsent.expected .established (fun _ => .established) = .established ∧
      expressConsent.expected .established .established (fun _ => .established) = .established := by
  decide

-- 第5条第一款第二项以参加诉讼为共同前提：仅实体答辩而无参加诉讼不构成拟制接受。
example :
    deemedConsent.expected .established .negated .negated .established .negated .negated .negated =
      .negated := rfl

-- 第9条：境内相关行为与动产损失均成立时不享有豁免；四类损害均否定时不成立。
example :
    tortLiability.expected .established .negated .negated .established .negated = .established ∧
      tortLiability.expected .established .negated .negated .negated .negated = .negated := by
  decide

-- 按原文顺序锁定主引文及全部辅引文位置。
example :
    let pos := fun (s : LawSource.SourceText) => (s.provision.article, s.provision.paragraph)
    [defaultImmunity.reading, expressModes.reading, expressConsent.reading,
     deemedConsent.reading, reliefReading1.reading, reliefReading2.reading,
     nonDeemedModes.reading, noDeemedConsent.reading, tortLiability.reading].map
      (fun r => (pos r.source, r.supporting.map (fun x => pos x.source))) =
    [((3, "1"), []),
     ((4, "1"), []),
     ((4, "1"), [(4, "1.1"), (4, "1.2"), (4, "1.3"), (4, "1.4"), (4, "1.5")]),
     ((5, "1"), [(5, "1.1"), (5, "1.2"), (5, "1.3"), (5, "1.4")]),
     ((5, "2"), []),
     ((5, "2"), []),
     ((6, "1"), []),
     ((6, "1"), [(6, "1.1"), (6, "1.2"), (6, "1.3")]),
     ((9, "1"), [])] := rfl

end CnLaw.Semantics.Constitutional.Immunity.JurisdictionConsent
