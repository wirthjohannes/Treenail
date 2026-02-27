package de.tudarmstadt.esa.treenail.codegen;

import de.tudarmstadt.esa.treenail.App;
import org.eclipse.emf.ecore.EObject;
import org.eclipse.xtext.nodemodel.util.NodeModelUtils;

public interface BaseCodegen {
    static String getFilePositionS(EObject object) {
        var res = object.eResource();
        String location = res.getURI().toString();
        var node = NodeModelUtils.getNode(object);
        if (node != null) {
            int line = node.getStartLine();    // 1-based
            location += " line: " + line;
        }
        return location;
    }
    default String getFilePosition(EObject object) {
        return BaseCodegen.getFilePositionS(object);
    }

    static void checkS(Boolean test, String message, EObject object) {
        assert test: message + " (" + getFilePositionS(object) + ")";
    }

    default void check(Boolean test, String message, EObject object) {
        BaseCodegen.checkS(test, message, object);
    }

    default void error(String message, EObject eObject) {
        check(false, message, eObject);
    }

    static void warnS(String message, EObject object) {
        System.err.println(message + " (" + getFilePositionS(object) + ")");
    }

    default void warn(String message, EObject object) {
        BaseCodegen.warnS(message, object);
    }

    default String emitString(EObject eObject, String format, Object... args) {
        var string =  String.format(format, args);
        if (App.includeCoreDSLReferences) return string + " //" + BaseCodegen.getFilePositionS(eObject);
        else return string;
    }
}
