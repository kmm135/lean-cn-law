## 外国国家豁免法中的明示接受、拟制接受与管辖豁免例外边界

[《外国国家豁免法》](https://www.mfa.gov.cn/wjb_673085/zfxxgk_674865/zcfg/fl/202309/t20230901_11137076.shtml)（2023-09-01 通过并公布，2024-01-01 起施行，`cn_02_052`）

模块与命名空间均为 `CnLaw.Semantics.Constitutional.Immunity.JurisdictionConsent`。

第3条确立管辖豁免原则与「本法另有规定」的例外通道。第4条列明五类明示接受管辖的方式，第五项为开放列举；第5条第一款列四类拟制接受情形，第二款为第二项情形的补救窗口；第6条列三类不视为接受管辖的边界；第9条规定境内相关行为侵权赔偿诉讼的例外。各模型结论值表示该条自身规范结论的状态，事实未核时保持未决。与同法第13–15、21、22条财产豁免专题的[模型](../../../CnLaw/Semantics/Constitutional/Immunity/StateProperty.lean)分别适用。

| 法条与证明 | 情形 | 判断依据 | 定理 |
| --- | --- | --- | --- |
| [第3条](../../../CnLaw/Semantics/Constitutional/Immunity/JurisdictionConsent.lean#L107) | 管辖豁免原则 | 本法其他条文未设例外（negated）时豁免成立；例外成立（established）时豁免被否定；例外未决时豁免未决。 | `CnLaw.Semantics.Constitutional.Immunity.JurisdictionConsent.default_immunity_established_iff`、`CnLaw.Semantics.Constitutional.Immunity.JurisdictionConsent.default_immunity_negated_iff` |
| [第4条](../../../CnLaw/Semantics/Constitutional/Immunity/JurisdictionConsent.lean#L135) | 明示接受五类方式 | 国际条约、书面协议、向处理案件的法院提交书面文件、通过外交渠道等方式向国家提交书面文件、其他明示方式，第五项为开放列举的残余项。 | `CnLaw.Semantics.Constitutional.Immunity.JurisdictionConsent.express_open_ended` |
| [第4条](../../../CnLaw/Semantics/Constitutional/Immunity/JurisdictionConsent.lean#L160) | 明示接受不享有管辖豁免 | 诉讼就该事项或者案件提起且五类方式任一成立时，不享有管辖豁免；任一方式未决且无成立方式时未决；起诉不对应该事项或者案件时，明示接受路径不排除豁免。 | `CnLaw.Semantics.Constitutional.Immunity.JurisdictionConsent.express_consent_established_iff`、`CnLaw.Semantics.Constitutional.Immunity.JurisdictionConsent.express_consent_negated_iff`、`CnLaw.Semantics.Constitutional.Immunity.JurisdictionConsent.express_consent_undetermined_iff` |
| [第5条第一款](../../../CnLaw/Semantics/Constitutional/Immunity/JurisdictionConsent.lean#L217) | 视为接受管辖的四类情形 | 作为原告起诉；作为被告参加诉讼并就实体问题答辩或者提出反诉（参加诉讼为共同前提）；作为第三人参加诉讼；作为原告起诉或者作为第三人提出请求时因相同法律关系或者事实被提起反诉。 | `CnLaw.Semantics.Constitutional.Immunity.JurisdictionConsent.deemed_consent_established_iff`、`CnLaw.Semantics.Constitutional.Immunity.JurisdictionConsent.deemed_consent_negated_iff`、`CnLaw.Semantics.Constitutional.Immunity.JurisdictionConsent.deemed_consent_undetermined_iff` |
| [第5条第二款](../../../CnLaw/Semantics/Constitutional/Immunity/JurisdictionConsent.lean#L271) | 补救窗口·读法一 | 「上述答辩」限实体答辩，合理时间作资格要件：前款第二项情形成立、实体答辩前不可能知道可主张豁免的事实且在合理时间内主张时，补救成立。 | `CnLaw.Semantics.Constitutional.Immunity.JurisdictionConsent.relief_reading1_established_iff` |
| [第5条第二款](../../../CnLaw/Semantics/Constitutional/Immunity/JurisdictionConsent.lean#L286) | 补救窗口·读法二 | 「上述答辩」及于第二项全部情形，合理时间作程序指引：前款第二项任一情形成立且作出答辩前不可能知道可主张豁免的事实时，补救成立。 | `CnLaw.Semantics.Constitutional.Immunity.JurisdictionConsent.relief_reading2_established_iff` |
| [第5条第二款](../../../CnLaw/Semantics/Constitutional/Immunity/JurisdictionConsent.lean#L321) | 两读法分歧点 | 反诉触发、实体答辩被否定、不可能知道成立且合理时间成立时，读法一得出否定（negated），读法二得出补救成立（established）。 | `CnLaw.Semantics.Constitutional.Immunity.JurisdictionConsent.relief_readings_diverge` |
| [第5条第二款](../../../CnLaw/Semantics/Constitutional/Immunity/JurisdictionConsent.lean#L327) | 第二项情形未成立 | 前款第二项情形未成立时，两读法均保持未决，不输出否定。 | `CnLaw.Semantics.Constitutional.Immunity.JurisdictionConsent.relief_outside_undetermined` |
| [第6条](../../../CnLaw/Semantics/Constitutional/Immunity/JurisdictionConsent.lean#L354) | 不视为接受管辖的三类情形 | 仅为主张豁免而应诉答辩；外国国家的代表出庭作证；同意在特定事项或者案件中适用中国法律。任一成立即不视为接受；三类均否定仅表示本条不适用，不当然等于视为接受。 | `CnLaw.Semantics.Constitutional.Immunity.JurisdictionConsent.no_deemed_established_iff`、`CnLaw.Semantics.Constitutional.Immunity.JurisdictionConsent.no_deemed_negated_iff`、`CnLaw.Semantics.Constitutional.Immunity.JurisdictionConsent.no_deemed_undetermined_iff` |
| [第9条](../../../CnLaw/Semantics/Constitutional/Immunity/JurisdictionConsent.lean#L399) | 境内相关行为侵权赔偿诉讼例外 | 单一前置要件为「在中华人民共和国领域内的相关行为」，四类损害为析取：人身伤害、死亡、动产损失、不动产损失。前置要件或损害未明且无成立损害时未决。 | `CnLaw.Semantics.Constitutional.Immunity.JurisdictionConsent.tort_liability_established_iff`、`CnLaw.Semantics.Constitutional.Immunity.JurisdictionConsent.tort_liability_negated_iff`、`CnLaw.Semantics.Constitutional.Immunity.JurisdictionConsent.tort_liability_undetermined_iff` |

第5条第二款「上述答辩」是否及于反诉触发情形、合理时间属于资格要件还是程序指引，原文未明确，模型中两种读法并列比较，分歧点由 `relief_readings_diverge` 固定，留待法学复核。第4条第五项按原文保持开放列举，未列明的明示方式归于残余项。事实输入分成立、否定、未决三值，未决不作否定使用；方式是否成立、事项对应性、损害类型与「相关行为」的界定均须另行核定。
